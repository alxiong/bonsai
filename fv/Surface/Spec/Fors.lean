import Surface.Spec.Digest
import Surface.Spec.Keys
import Surface.Spec.Merkle

/-!
# FORS

The few-time signature of the message digest: at each position of the hypertree, eighteen trees
of height 10, of which a signature opens one leaf each.

Plan: spec section 3 (address types 3, 4 and 6, and the FORS node indices), spec section 5
(step 2), spec section 6 (step 3).

- **Indices.** The indices of FORS nodes count across all eighteen trees: the node at height `j`
  and position `i` of tree `t` has index `t·2^(10−j) + i`. So the leaf that the FORS index
  `indices[t]` selects has the absolute index `1024·t + indices[t]`, and the root of tree `t` is
  the node at height 10 and index `t`.
- **Hashes.** `forsSecret` is F at type 6 of SK.seed, `forsLeaf` is F at type 3 and height 0 of a
  secret, `forsParent` is H at type 3, and `forsPublicKey` is T at type 4 of the eighteen roots.
- **Signing.** `forsTree` builds one tree with `subtree` of `Merkle.lean`, and `forsSign` gives
  the eighteen proofs and the public key.
- **Verification.** `forsRootFromProof` recovers one root with `rootFromPath` of `Merkle.lean`,
  and `forsPublicKeyFromSig` the public key.

`ForsProof` is the part of a signature for one tree. Its bytes are in `Signature.lean`.
-/

namespace Surface.Spec

variable {m : Type → Type} [Monad m]

/-- One FORS proof, 220 bytes: the revealed secret, then its ten siblings from leaf to root. -/
structure ForsProof where
  secret : Node
  path : AuthPath forsHeight
  deriving DecidableEq

/-! ## Secrets, leaves, parents and the public key -/

/-- The FORS secret at absolute index `x` of the FORS instance at `p`: F(A, SK.seed) with A of
type 6. -/
def forsSecret (H : Hashes m) (k : Seeds) (p : Position) (x : Nat) : m Node :=
  H.F k.S (p.forsSecret x) k.skSeed

/-- The FORS leaf at absolute index `x` of the FORS instance at `p`: F of its secret at type 3,
height 0. -/
def forsLeaf (H : Hashes m) (S : Node) (p : Position) (x : Nat) (secret : Node) : m Node :=
  H.F S (p.forsNode 0 x) secret

/-- The FORS parent at height `h` and absolute index `i`: H at type 3. -/
def forsParent (H : Hashes m) (S : Node) (p : Position) (h i : Nat) (L R : Node) : m Node :=
  H.H S (p.forsNode h i) L R

/-- The public key of the FORS instance at `p`, from its eighteen roots in order: T at type 4. -/
def forsPublicKey (H : Hashes m) (S : Node) (p : Position) (roots : Vector Node forsTrees) :
    m Node :=
  H.T S p.forsRoots roots.toArray

/-! ## Signing (spec section 5, step 2) -/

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

/-! ## Verification (spec section 6, step 3) -/

/-- The root of FORS tree `t` recovered from a proof for index `index`. The secret is the leaf
with absolute index `1024·t + index`. -/
def forsRootFromProof (H : Hashes m) (S : Node) (p : Position) (t index : Nat)
    (proof : ForsProof) : m Node := do
  let x := 2 ^ forsHeight * t + index
  let leaf ← forsLeaf H S p x proof.secret
  rootFromPath (forsParent H S p) 0 x leaf proof.path.toList

/-- The FORS public key recovered from the eighteen proofs of a signature. -/
def forsPublicKeyFromSig (H : Hashes m) (S : Node) (p : Position) (indices : ForsIndices)
    (proofs : Vector ForsProof forsTrees) : m Node := do
  let roots ← Vector.ofFnM fun t : Fin forsTrees => forsRootFromProof H S p t indices[t] proofs[t]
  forsPublicKey H S p roots

end Surface.Spec
