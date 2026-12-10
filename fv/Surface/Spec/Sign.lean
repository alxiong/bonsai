import Surface.Spec.KeyGen

/-!
# Signing

`sign`, returning `none` when a counter search is exhausted.

Plan: `fv/plans/assumptions.md` (exhaustion semantics); spec section 5.

`signDetail` computes the signature together with the intermediate values that the test vectors
record, and `sign` is its signature. The definitions that `fv/plans/lemmas.md` names:

- `smallestCounter` is the search over counters 0 to 2^32 − 1, used for the randomizer (step 1)
  and for each one-time counter (step 3);
- `otsCounter` is the smallest-counter search of one one-time key (OTS2);
- `signedNode` is the node that the one-time key at a position signs (OTS1).
-/

namespace Surface.Spec

variable {m : Type → Type} [Monad m]

/-! ## Counter search -/

/-- The first counter among `c, c + 1, …` for which `attempt` gives a result, trying at most
`fuel` counters. -/
def searchFrom {α : Type} (attempt : UInt32 → m (Option α)) :
    (fuel : Nat) → (c : UInt32) → m (Option (UInt32 × α))
  | 0, _ => pure none
  | fuel + 1, c => do
    match ← attempt c with
    | some result => return some (c, result)
    | none => searchFrom attempt fuel (c + 1)

/-- The smallest counter from 0 to 2^32 − 1 for which `attempt` gives a result, with that result.
`none` if no counter does: the search is exhausted. -/
def smallestCounter {α : Type} (attempt : UInt32 → m (Option α)) : m (Option (UInt32 × α)) :=
  searchFrom attempt (2 ^ 32) 0

/-! ## Step 1: the randomizer -/

/-- The randomizer candidate of counter `c` and its digest D, if the key accepts the position J
of D. -/
def randomizerCandidate (H : Hashes m) (sk : SecretKey) (M : Bytes) (c : UInt32) :
    m (Option (Node × Digest512)) := do
  let R ← H.randomizer sk.skPrf sk.S M c
  let D ← messageDigest H R sk.publicKey M
  return if acceptsPosition sk.mode (positionJ D) then some (R, D) else none

/-- The first accepted randomizer: its counter, R and D. -/
def findRandomizer (H : Hashes m) (sk : SecretKey) (M : Bytes) :
    m (Option (UInt32 × Node × Digest512)) :=
  smallestCounter (randomizerCandidate H sk M)

/-! ## Step 2: FORS -/

/-- The FORS secret at absolute index `x` of the FORS instance at `p`: F(A, SK.seed) with A of
type 6. -/
def forsSecret (H : Hashes m) (k : Seeds) (p : Position) (x : Nat) : m Node :=
  H.F k.S (p.forsSecret x) k.skSeed

/-- The root of FORS tree `t` of the FORS instance at `p`, and the ten siblings, from leaf to
root, of its leaf `index`. -/
def forsTree (H : Hashes m) (k : Seeds) (p : Position) (t index : Nat) :
    m (Node × AuthPath forsHeight) :=
  subtree
    (leafAt := fun x => do forsLeaf H k.S p x (← forsSecret H k p x))
    (hashParent := forsParent H k.S p)
    (x := index)
    forsHeight t

/-- The public key of the FORS instance at `p`, and the eighteen proofs for `indices`: for each
tree `t`, the secret at absolute index `1024·t + indices[t]` and its ten siblings. The public key
is T at type 4 of the eighteen roots in order. -/
def forsSign (H : Hashes m) (k : Seeds) (p : Position) (indices : ForsIndices) :
    m (Node × Vector ForsProof forsTrees) := do
  let trees ← Vector.ofFnM fun t : Fin forsTrees => do
    let (root, path) ← forsTree H k p t indices[t]
    let secret ← forsSecret H k p (2 ^ forsHeight * t + indices[t])
    return (root, ({ secret, path } : ForsProof))
  let publicKey ← forsPublicKey H k.S p (trees.map (·.1))
  return (publicKey, trees.map (·.2))

/-! ## Step 3: XMSS -/

/-- The digits that the counter `c` gives for the node `V` under the one-time key at `p`, if the
digit hash has a zero leading bit and digit sum 232. -/
def otsAttempt (H : Hashes m) (S : Node) (p : Position) (V : Node) (c : UInt32) :
    m (Option (Vector Nat chains)) := do
  let G ← digitHash H S p V c
  return if qualifies G then some (digits G) else none

/-- The smallest qualifying counter of the one-time key at `p` for the node `V`, with its
digits (spec section 5, "One counter per one-time key"). -/
def otsCounter (H : Hashes m) (S : Node) (p : Position) (V : Node) :
    m (Option (UInt32 × Vector Nat chains)) :=
  smallestCounter (otsAttempt H S p V)

/-- The one-time signature of the node `V` under the key at `p`: the smallest qualifying counter,
and each chain secret advanced by its digit. -/
def otsSign (H : Hashes m) (k : Seeds) (p : Position) (V : Node) :
    m (Option (UInt32 × Vector Node chains)) := do
  let some (counter, digits) ← otsCounter H k.S p V | return none
  let values ← Vector.ofFnM fun i : Fin chains => otsChainValue H k p i digits[i]
  return some (counter, values)

/-- One layer of a signature: the one-time signature of `V` under the key at `p` and the
authentication path of that key, together with the root of its tree. -/
def xmssSign (H : Hashes m) (k : Seeds) (p : Position) (V : Node) :
    m (Option (XmssSig (height p.layer) × Node)) := do
  let some (counter, chains) ← otsSign H k p V | return none
  let (root, path) ← xmssTree H k p
  return some ({ counter, chains, path }, root)

/-- The node that the one-time key at `p` signs: at layer 0 the public key of the FORS instance
at `p`, and at layers 1 and 2 the root of the tree below `p`. The tree below the leaf `leaf` of
tree `tree` has tree number `tree · 2^h + leaf` in the layer below, where `h` is the height of
the layer of `p`. The node is computed by `forsSign` and `xmssTree`, the functions that signing
uses, with every FORS index and the leaf set to zero. -/
def signedNode (H : Hashes m) (k : Seeds) (p : Position) : m Node :=
  match p.layer with
  | 0 => (·.1) <$> forsSign H k p (Vector.replicate forsTrees 0)
  | 1 => xmssRoot H k 0 (p.tree <<< (height 1).toUInt32 ||| p.leaf)
  | 2 => xmssRoot H k 1 (p.tree <<< (height 2).toUInt32 ||| p.leaf)

/-! ## Signing -/

/-- A signature with the intermediate values of its computation. -/
structure SignDetail where
  /-- The counter of the accepted randomizer. -/
  randomizerCounter : UInt32
  /-- The eighteen FORS indices of the digest. -/
  forsIndices : ForsIndices
  /-- The position J of the digest. -/
  J : HypertreeIndex
  /-- The public key of the FORS instance at J, which the one-time key of layer 0 signs. -/
  forsPublicKey : Node
  /-- The roots of the trees on the path, from layer 0. The one-time key of the next layer signs
  each of the first two, and the last is `PK.root`. -/
  layerRoots : Vector Node numLayers
  signature : Signature

/-- Signs the message `M` (spec section 5), keeping the intermediate values. `none` if the
randomizer search or a one-time counter search is exhausted. -/
def signDetail (H : Hashes m) (sk : SecretKey) (M : Bytes) : m (Option SignDetail) := do
  let k := sk.toSeeds
  let some (randomizerCounter, R, D) ← findRandomizer H sk M | return none
  let J := positionJ D
  let p0 := position 0 J
  let (V0, fors) ← forsSign H k p0 (forsIndices D)
  let some (layer0, V1) ← xmssSign H k p0 V0 | return none
  let p1 := position 1 p0.tree
  let some (layer1, V2) ← xmssSign H k p1 V1 | return none
  let p2 := position 2 p1.tree
  let some (layer2, V3) ← xmssSign H k p2 V2 | return none
  return some
    { randomizerCounter
      forsIndices := forsIndices D
      J
      forsPublicKey := V0
      layerRoots := #v[V1, V2, V3]
      signature := { R, fors, layer0, layer1, layer2 } }

/-- Signs the message `M` (spec section 5). `none` if a counter search is exhausted: the
operation ends without a signature. -/
def sign (H : Hashes m) (sk : SecretKey) (M : Bytes) : m (Option Signature) := do
  return (← signDetail H sk M).map (·.signature)

end Surface.Spec
