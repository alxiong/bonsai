import Extracted.Types
import Refinement.Bytes
import Surface.Spec.Address

/-!
# Values

The values of the Aeneas model as values of `Surface.Spec`, for the statements of the signer
refinement (`Refinement/SignerStatement.lean`):

- `node`: a Rust `[u8; 20]` as a `Node`;
- `u32`: a Rust `u32` as a `UInt32`;
- `positionOf`: a Rust `Position` with a layer below 3 as a `Position`.

The proofs use the same definitions.
-/

namespace Refinement

open Aeneas.Std (U8 U32 Usize)
open Refinement.Bytes
open Surface.Spec
open zpq_blake2_160

/-- A Rust node as a specification node. -/
def node (a : Aeneas.Std.Array U8 20#usize) : Node := ⟨ofArray a, size_ofArray a⟩

/-- A Rust `u32` as a `UInt32`. -/
def u32 (x : U32) : UInt32 := UInt32.ofBitVec x.bv

/-- A Rust position whose layer is 0, 1 or 2 as a specification position: the same layer, tree
and leaf. -/
def positionOf (key : hash.Position) (h : key.layer.val < 3) : Position :=
  { layer := ⟨key.layer.val, h⟩, tree := u32 key.tree, leaf := u32 key.leaf }

end Refinement
