import Surface.Spec.Hash

/-!
# Pruning

Live positions and derived siblings of regular keys.

Plan: spec section 1.4; spec section 4 (item 3); spec section 5 (steps 1 and 3).

A regular key builds, in each tree, only the leaves below the left node at the live height of the
layer. Above that node it takes each right sibling from SK.prf instead of building it. The tree
computation with these siblings is `prunedSubtree` (`Merkle.lean`). The verifier does not use
anything in this file.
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

/-- The derived right sibling at height `h` of the tree of `p`:
first20(BLAKE2b-512(key = SK.prf, S || derived sibling label || A)), where A has type 2 at the
layer and tree of `p` and words (0, h, 1). -/
def derivedSibling (H : Hashes m) (S prf : Node) (p : Position) (h : Nat) : m Node :=
  H.sibling prf S (p.treeNode h 1)

end Surface.Spec
