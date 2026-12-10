import Surface.Spec.Merkle
import Surface.Spec.Pruning
import Surface.Spec.Wots

/-!
# XMSS

One tree of the hypertree and one layer of a signature: the tree over the one-time public keys
of a position, the one-time signature of a node under one of its leaves, and the authentication
path of that leaf.

Plan: spec section 3 (address type 2), spec section 4 (item 3), spec section 5 (step 3), spec
section 6 (step 4).

- **Hashes.** `treeParent` is H at type 2. `derivedSibling` is a right sibling that a regular key
  takes from SK.prf instead of building it.
- **The tree.** `xmssTree` builds the tree of a position with `prunedSubtree` of `Merkle.lean`.
  Its leaves are the one-time public keys `otsLeaf` of `Wots.lean`, and `builtHeight` of
  `Pruning.lean` says how much of the tree the key builds. `xmssRoot` is the root. Key generation
  and signing both use them.
- **Signing.** `xmssSign` is one layer of a signature, with the root of its tree.
- **Verification.** `xmssRootFromSig` recovers the root from one layer, with `rootFromPath` of
  `Merkle.lean`.

`XmssSig` is the part of a signature for one layer. Its bytes are in `Signature.lean`.
-/

namespace Surface.Spec

variable {m : Type → Type} [Monad m]

/-- The part of a signature for one layer with trees of height `h`: the four-byte counter, the 53
chain values, then the authentication path of `h` siblings from leaf to root. -/
structure XmssSig (h : Nat) where
  counter : UInt32
  chains : Vector Node chains
  path : AuthPath h
  deriving DecidableEq

/-! ## Parents and derived siblings -/

/-- The hypertree parent at height `h` and index `i` of the tree of `p`: H at type 2. -/
def treeParent (H : Hashes m) (S : Node) (p : Position) (h i : Nat) (L R : Node) : m Node :=
  H.H S (p.treeNode h i) L R

/-- The derived right sibling at height `h` of the tree of `p`:
first20(BLAKE2b-512(key = SK.prf, S || derived sibling label || A)), where A has type 2 at the
layer and tree of `p` and words (0, h, 1). -/
def derivedSibling (H : Hashes m) (S prf : Node) (p : Position) (h : Nat) : m Node :=
  H.sibling prf S (p.treeNode h 1)

/-! ## The tree (spec section 4, item 3) -/

/-- The root of the tree of `p`, and the authentication path of the leaf of `p`.

Custody builds all the leaves and folds them to the root in index order. Regular builds the
leaves below the left node at the live height, and above it combines the accumulated left node
with the derived right sibling at each height. The path of a leaf outside the built slice is not
an authentication path. -/
def xmssTree (H : Hashes m) (k : Seeds) (p : Position) : m (Node × AuthPath (height p.layer)) :=
  prunedSubtree
    (leafAt := fun i => otsLeaf H k { p with leaf := i.toUInt32 })
    (hashParent := treeParent H k.S p)
    (siblingAt := derivedSibling H k.S k.skPrf p)
    (built := builtHeight k.mode p.layer)
    (x := p.leaf.toNat)
    (height p.layer)

/-- The root of tree `tree` of layer `layer`. -/
def xmssRoot (H : Hashes m) (k : Seeds) (layer : Fin numLayers) (tree : UInt32) : m Node :=
  (·.1) <$> xmssTree H k { layer, tree, leaf := 0 }

/-! ## Signing (spec section 5, step 3) -/

/-- One layer of a signature: the one-time signature of `V` under the key at `p` and the
authentication path of that key, together with the root of its tree. -/
def xmssSign (H : Hashes m) (k : Seeds) (p : Position) (V : Node) :
    m (Option (XmssSig (height p.layer) × Node)) := do
  let some (counter, chains) ← otsSign H k p V | return none
  let (root, path) ← xmssTree H k p
  return some ({ counter, chains, path }, root)

/-! ## Verification (spec section 6, step 4) -/

/-- The root of the tree of `p` recovered from one layer of a signature over the node `V`, or
`none` if the one-time signature is rejected. The authentication path folds into the one-time
public key with H at type 2. -/
def xmssRootFromSig (H : Hashes m) (S : Node) (p : Position) (V : Node)
    (layer : XmssSig (height p.layer)) : m (Option Node) := do
  let some leaf ← otsPublicKeyFromSig H S p V layer.counter layer.chains | return none
  some <$> rootFromPath (treeParent H S p) 0 p.leaf.toNat leaf layer.path.toList

end Surface.Spec
