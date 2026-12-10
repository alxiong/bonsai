import Surface.Spec.Address

/-!
# Pruning

The positions at which a regular key signs, and the part of each tree that a key builds.

Plan: spec section 1.4; spec section 4 (item 3); spec section 5 (steps 1 and 3).

A regular key builds, in each tree, only the leaves below the left node at the live height of the
layer. Above that node it takes each right sibling from SK.prf instead of building it. So it
signs only at the live positions, those whose leaf is in the built slice at every layer.

- `isLive` and `acceptsPosition` are the test of the randomizer search (`Sign.lean`).
- `builtHeight` is the height up to which `xmssTree` (`Xmss.lean`) builds a tree. The tree
  computation above that height is `prunedSubtree` (`Merkle.lean`), with the siblings
  `derivedSibling` (`Xmss.lean`).

The verifier does not use anything in this file.
-/

namespace Surface.Spec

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

end Surface.Spec
