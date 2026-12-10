import Surface.Spec.Verify
import Surface.Spec.Pruning

/-!
# Key generation

Seed derivation from the master key K, and the public key, in both key modes.

Plan: spec section 4.

Key generation takes three inputs with types of their own: the 40-byte secret `K : MasterKey`, the
public seed `S : Node` and the `Mode`. `deriveSeeds` gives SK.seed and SK.prf, and `Seeds` holds
them with `S` and the mode: everything that a node of the key is computed from.

The file also defines the nodes that the signer computes from its secrets: one-time secrets and
public keys (items 1 and 2) and the trees of the hypertree with their authentication paths
(item 3). Signing uses the same definitions for the trees it builds.
-/

namespace Surface.Spec

variable {m : Type → Type} [Monad m]

/-- What every node of a key is computed from: the mode, the public seed `S` and the two derived
secrets SK.seed and SK.prf. -/
structure Seeds where
  mode : Mode
  S : Node
  skSeed : Node
  skPrf : Node
  deriving DecidableEq

/-- A signing key: the seeds and `PK.root`. -/
structure SecretKey extends Seeds where
  root : Node
  deriving DecidableEq

/-- The public key `S || PK.root` of a signing key. -/
def SecretKey.publicKey (sk : SecretKey) : PublicKey := { S := sk.S, root := sk.root }

/-- SK.seed and SK.prf from the 40-byte secret `K` and the mode:
first20(BLAKE2b-512(key = K, key label || mode byte || role byte || BLAKE2b-512(P))) for role
bytes 0 and 1. -/
def deriveSeeds (H : Hashes m) (K : MasterKey) (mode : Mode) : m (Node × Node) := do
  let hashP ← H.paramHash
  let skSeed ← K.skSeed H mode hashP
  let skPrf ← K.skPrf H mode hashP
  return (skSeed, skPrf)

/-! ## One-time keys (items 1 and 2) -/

/-- The secret of chain `index` of the one-time key at `p`: F(A, SK.seed) with A of type 5. -/
def otsSecret (H : Hashes m) (k : Seeds) (p : Position) (index : Nat) : m Node :=
  H.F k.S (p.otsSecret index) k.skSeed

/-- The value at step `step` of chain `index` of the one-time key at `p`: its secret advanced
through steps 0 to `step − 1`. -/
def otsChainValue (H : Hashes m) (k : Seeds) (p : Position) (index step : Nat) : m Node := do
  chain H k.S p index (← otsSecret H k p index) 0 step

/-- The public key of the one-time key at `p`, a leaf of the hypertree: each of the 53 secrets
advanced through seven chain steps, and the chain ends hashed in order with T at type 1. -/
def otsLeaf (H : Hashes m) (k : Seeds) (p : Position) : m Node := do
  let ends ← Vector.ofFnM fun i : Fin chains => otsChainValue H k p i chainSteps
  otsPublicKey H k.S p ends

/-! ## Trees (item 3) -/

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

/-! ## Key generation -/

/-- Key generation from the 40-byte secret `K`, the public seed `S` and the mode. `PK.root` is
the root of the top tree: layer 2, tree 0. -/
def keyGen (H : Hashes m) (K : MasterKey) (S : Node) (mode : Mode) : m SecretKey := do
  let (skSeed, skPrf) ← deriveSeeds H K mode
  let k : Seeds := { mode, S, skSeed, skPrf }
  let root ← xmssRoot H k 2 0
  return { k with root }

end Surface.Spec
