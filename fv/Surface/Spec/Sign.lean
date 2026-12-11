import Surface.Spec.Counter
import Surface.Spec.Digest
import Surface.Spec.Fors
import Surface.Spec.Pruning
import Surface.Spec.Signature
import Surface.Spec.Xmss

/-!
# Signing

`sign`, returning `none` when a counter search is exhausted.

Plan: `fv/plans/assumptions.md` (exhaustion semantics); spec section 5.

`signDetail` computes the signature together with the intermediate values that the test vectors
record, and `sign` is its signature. Each step is a function of the file of its component:

- step 1: `findRandomizer`, here, is the search `smallestCounter` (`Counter.lean`) for the first
  randomizer whose digest (`Digest.lean`) has a position that the key accepts (`acceptsPosition`
  in `Pruning.lean`). A candidate is `randomizerCandidate`: R from SK.prf, the message and the
  counter (`Hashes.randomizer`), then D and its position J. Custody accepts the first candidate,
  and regular the first with a live position, about one in 512;
- step 2: `forsSign` (`Fors.lean`) at the position J of the digest;
- step 3: `xmssSign` (`Xmss.lean`) at each of the three layers. It signs the node with `otsSign`
  (`Wots.lean`), whose counter is the smallest-counter search `otsCounter` (OTS2 of
  `fv/plans/lemmas.md`). Each layer signs the root of the layer below, and takes its tree and
  its leaf from the tree number of the layer below.

Signing is deterministic: the key and the message decide the signature.

**Why `sign` returns an `Option`.** Spec section 5 says that exhausting a counter ends the
operation without a signature. `sign` returns `none` when the randomizer search or a one-time
counter search tries all 2^32 counters without success, and `some` of the signature otherwise.
In the security games a signing query answered with `none` is a failure that the adversary sees,
and its message still counts as queried (`Surface/Games.lean`). The Rust signer panics in that
case instead, and its refinement theorems map the panic to `none`.

`signedNode` is the node that the one-time key at a position signs (OTS1 of
`fv/plans/lemmas.md`): the FORS public key at layer 0, the root of the tree below at layers 1 and
2. It depends only on the seeds and the position, not on the message. `sign` does not use it; it
states, for the proofs (`Bonsai/Ots.lean`) and the signer refinement, what each one-time key
signs.

Nothing here counts signatures: the signing budget of a key is a requirement on its operator
(`Surface/Assumptions.lean`).
-/

namespace Surface.Spec

variable {m : Type → Type} [Monad m]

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

/-! ## Steps 2 and 3, and the signature -/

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

/-! ## The node that a one-time key signs -/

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

end Surface.Spec
