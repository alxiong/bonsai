import Surface.Spec.Merkle
import Surface.Spec.Signature

/-!
# Pruning

Live positions and derived siblings of regular keys.

Plan: spec section 1.4; spec section 4 (item 3); spec section 5 (steps 1 and 3).

A regular key builds, in each tree, only the leaves below the left node at the live height of the
layer. Above that node it takes each right sibling from SK.prf instead of building it. The
verifier does not use anything in this file.
-/

namespace Surface.Spec

variable {m : Type → Type} [Monad m]

/-! ## Live positions -/

/-- The position bits that select omitted subtrees of a regular key: bits 25 to 31, 15 and 7,
counting from the least significant bit as zero. -/
def prunedPositionBits : UInt32 := 0xFE008080

/-- Whether a regular key can sign at position `J`: `(J & 0xFE008080) == 0`. -/
def isLive (J : HypertreeIndex) : Bool := J &&& prunedPositionBits == 0

/-- Whether a key of mode `mode` accepts a randomizer candidate with position `J` (spec
section 5, step 1). Custody accepts every position and regular accepts the live positions. -/
def acceptsPosition (mode : Mode) (J : HypertreeIndex) : Bool :=
  match mode with
  | .regular => isLive J
  | .custody => true

/-- Height of the subtree that a key of mode `mode` builds in each tree of a layer: the live
height for regular and the full height for custody. -/
def builtHeight (mode : Mode) (layer : Fin numLayers) : Nat :=
  match mode with
  | .regular => liveHeight layer
  | .custody => height layer

/-- Whether leaf `leaf` of a tree at layer `layer` is in the slice that a regular key builds:
leaves 0 to 127 in layers 0 and 1, and leaves 0 to 511 in layer 2. -/
def inLiveSlice (layer : Fin numLayers) (leaf : UInt32) : Bool := leaf.toNat < 2 ^ liveHeight layer

/-! ## Derived siblings -/

/-- The leftmost node at height `h` of a tree whose leaves are built only below the leftmost node
at height `built`, and the authentication path of the built leaf selected by `x`.

Up to height `built` this is `subtree`. At each height `h` from `built`, `siblingAt h` is the
right sibling, the node at height `h` and index 1, and `hashParent (h + 1) 0` combines the
accumulated left node with it (spec section 4, item 3). The path ends with these siblings. -/
def prunedSubtree (leafAt : Nat → m Node) (hashParent : Nat → Nat → Node → Node → m Node)
    (siblingAt : Nat → m Node) (built x : Nat) : (h : Nat) → m (Node × AuthPath h)
  | 0 => subtree leafAt hashParent x 0 0
  | h + 1 =>
    if h + 1 ≤ built then subtree leafAt hashParent x (h + 1) 0
    else do
      let (left, path) ← prunedSubtree leafAt hashParent siblingAt built x h
      let right ← siblingAt h
      let node ← hashParent (h + 1) 0 left right
      return (node, path.push right)

/-- The derived right sibling at height `h` of the tree of `p`:
first20(BLAKE2b-512(key = SK.prf, S || derived sibling label || A)), where A has type 2 at the
layer and tree of `p` and words (0, h, 1). -/
def derivedSibling (H : Hashes m) (S prf : Node) (p : Position) (h : Nat) : m Node :=
  H.sibling prf S (p.treeNode h 1)

/-- The siblings of a signature that a regular key derives, in wire order: one at height 7 in
layer 0, one at height 7 in layer 1, and seven at heights 9 to 15 in layer 2. -/
def Signature.omittedSiblings (sig : Signature) : Array Node :=
  sig.layer0.path.toArray.extract (liveHeight 0) (height 0)
    ++ sig.layer1.path.toArray.extract (liveHeight 1) (height 1)
    ++ sig.layer2.path.toArray.extract (liveHeight 2) (height 2)

end Surface.Spec
