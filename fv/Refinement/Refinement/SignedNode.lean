import Refinement.SignFors
import Bonsai.Ots

/-!
# The node that a one-time key signs

Plan: `fv/plans/rust-refinement.md`, signer invariants (RB-SIGN); `fv/plans/lemmas.md` (OTS1).

`signed_node_refines` proves the statement `SignedNodeRefines` of
`Refinement/SignerStatement.lean`: the node that the Rust signer hands to the one-time key of
each layer is `signedNode` of the specification. At layer 0 it is the FORS public key that
`sign::fors_sign` returns (`fors_sign_spec`, `Refinement/SignFors.lean`). At layers 1 and 2 it is
the root of the tree that `sign::tree` builds in the layer below (`tree_spec`,
`Refinement/Tree.lean`).
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open Surface.Spec Bonsai.SpecLemmas
open zpq_blake2_160

/-- The node that the one-time key at `position 1 T` signs is the root of tree `T` of layer 0. -/
theorem signedNode_one (k : Seeds) (T : UInt32) :
    (signedNode Hashes.blake2 k (position 1 T)).run = (xmssRoot Hashes.blake2 k 0 T).run := by
  have h := Bonsai.position_tree_shiftLeft_or_leaf 1 T
  show (xmssRoot Hashes.blake2 k 0
    ((position 1 T).tree <<< (height 1).toUInt32 ||| (position 1 T).leaf)).run = _
  rw [h]

/-- The node that the one-time key at `position 2 T` signs is the root of tree `T` of layer 1. -/
theorem signedNode_two (k : Seeds) (T : UInt32) :
    (signedNode Hashes.blake2 k (position 2 T)).run = (xmssRoot Hashes.blake2 k 1 T).run := by
  have h := Bonsai.position_tree_shiftLeft_or_leaf 2 T
  show (xmssRoot Hashes.blake2 k 1
    ((position 2 T).tree <<< (height 2).toUInt32 ||| (position 2 T).leaf)).run = _
  rw [h]

/-- The root of levels whose last level is the single node `x`. -/
theorem rootOf_eq (levels : alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 20#usize))) (n : Nat)
    (x : Std.Array U8 20#usize) (hlen : levels.val.length = n + 1)
    (hx : (levels.val[n]!).val = [x]) : rootOf levels = some x := by
  have hl : levels.val.getLast? = some levels.val[n]! := by
    rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel, getElem!_pos levels.val n (by omega)]
    exact List.getElem?_eq_getElem (by omega)
  rw [rootOf, hl, Option.bind_some, hx]
  rfl

/-- **OTS1 in Rust.** The node that the signer computes for the one-time key of each layer is
`signedNode`. -/
theorem signed_node_refines : SignedNodeRefines := by
  intro signer hnew
  have hsk := keyRel_seedsOf signer hnew
  refine ⟨?_, ?_⟩
  · intro digest out secret hleaves
    obtain ⟨⟨pk, out', secret'⟩, heq, hpk, -⟩ := exists_ok_of_spec
      (fors_sign_spec signer (seedsOf signer) hsk digest hleaves out secret
        (Vector.replicate 18 0))
    exact ⟨pk, out', secret', heq, hpk⟩
  · intro L laps hlap key workers stopwatch h
    obtain ⟨⟨⟨levels, trace⟩, stopwatch'⟩, heq, hlen, ⟨x, hx, hnode⟩, -⟩ := exists_ok_of_spec
      (tree_spec laps hlap signer (seedsOf signer) hsk key (by omega) workers stopwatch)
    refine ⟨levels, trace, stopwatch', x, heq, rootOf_eq levels _ x hlen hx, ?_⟩
    rw [hnode]
    have hc : key.layer.val = 0 ∨ key.layer.val = 1 := by omega
    rcases hc with e | e
    · simp only [e]
      exact (signedNode_one _ _).symm
    · simp only [e]
      exact (signedNode_two _ _).symm

end Refinement
