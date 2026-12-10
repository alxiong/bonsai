import Refinement.Tree

/-!
# The leaves of the top tree on several threads

Plan: `fv/plans/rust-refinement.md`, RB-SIGN step 3.

With the `std` feature, `SigningKey::leaves` in `src/sign.rs` fills the leaves of a custody key's
top tree on several threads: it splits them with `chunks_mut(size)` and runs
`self.fill_leaves(key, i * size, chunk)` on chunk `i`. The extraction is the build without `std`,
which runs `self.fill_leaves(key, 0, &mut leaves)`. Aeneas does not translate threads, so this
file proves the statement about `fill_leaves` that the threaded build needs:
`leaf_chunks_refine : LeafChunksRefine` of `Refinement/SignerStatement.lean`. The call on chunk
`i` at offset `i * size` writes the leaves `i * size` onwards of the call on all of them, and the
chunks together are that call's leaves.
-/

namespace Refinement

open Aeneas Aeneas.Std Result
open Refinement.Bytes
open Surface.Spec Bonsai.SpecLemmas
open zpq_blake2_160

/-! ## Chunks of a list -/

/-- The chunks of `n` consecutive pieces of `size` elements, the last one shorter, together are
the list, when the list has at most `n * size` elements. -/
theorem flatten_chunks {α : Type} (size : Nat) :
    ∀ (n : Nat) (l : List α), l.length ≤ n * size →
      ((List.range n).map fun i => (l.drop (i * size)).take size).flatten = l
  | 0, l, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    simp [this]
  | n + 1, l, h => by
    have ih := flatten_chunks size n (l.drop size) (by
      rw [List.length_drop]
      rw [Nat.succ_mul] at h
      omega)
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
    have e : ((fun i => (l.drop (i * size)).take size) ∘ Nat.succ) =
        fun i => ((l.drop size).drop (i * size)).take size := by
      funext i
      simp only [Function.comp, List.drop_drop, Nat.succ_mul]
      congr 2
      omega
    rw [e, ih]
    simp

/-- A list has at most as many elements as its chunks can hold. -/
theorem length_le_chunks (size : Nat) (hs : 0 < size) (len : Nat) :
    len ≤ (len + size - 1) / size * size := by
  have h1 := Nat.div_add_mod (len + size - 1) size
  have h2 := Nat.mod_lt (len + size - 1) hs
  rw [Nat.mul_comm] at h1
  omega

/-- The chunks of `chunksOf`, in order, are the list. -/
theorem flatten_chunksOf {α : Type} (size : Nat) (hs : 0 < size) (l : List α) :
    (chunksOf size l).flatten = l :=
  flatten_chunks size _ l (length_le_chunks size hs l.length)

/-- The number of chunks. -/
theorem length_chunksOf {α : Type} (size : Nat) (l : List α) :
    (chunksOf size l).length = (l.length + size - 1) / size := by
  simp [chunksOf]

/-- Chunk `i` holds the elements from `i * size`, at most `size` of them. -/
theorem getElem!_chunksOf {α : Type} (size : Nat) (l : List α) (i : Nat)
    (hi : i < (chunksOf size l).length) :
    (chunksOf size l)[i]! = (l.drop (i * size)).take size := by
  rw [length_chunksOf] at hi
  simp [chunksOf, List.getElem!_eq_getElem?_getD, List.getElem?_range hi]

/-- A chunk starts inside the list. -/
theorem chunk_start_lt (size : Nat) (hs : 0 < size) (len i : Nat)
    (hi : i < (len + size - 1) / size) : i * size < len := by
  have h1 := Nat.div_mul_le_self (len + size - 1) size
  have h2 : (i + 1) * size ≤ (len + size - 1) / size * size := Nat.mul_le_mul_right size hi
  rw [Nat.succ_mul] at h2
  omega

/-! ## `fill_leaves` on a chunk -/

/-- `SigningKey::fill_leaves` writes, at index `j` of the chunk, the one-time public key at leaf
`start + j` of the tree. -/
theorem fill_leaves_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (p : Position) (hk : PosRel key p) (start : Usize)
    (chunk : Slice (Std.Array U8 20#usize)) (hmax : start.val + chunk.length ≤ Usize.max) :
    sign.SigningKey.fill_leaves signer key start chunk ⦃ r =>
      r.length = chunk.length ∧ ∀ j < chunk.length, node r.val[j]! =
        Id.run (xmssLeaf Hashes.blake2 k p (start.val + j)) ⦄ :=
  fill_leaves_loop_spec signer k hsk key p hk start chunk 0#usize hmax (by simp)
    (fun j hj => by simp at hj)

/-- **The chunks that the threads fill hold the leaves of one call of `fill_leaves`.** -/
theorem leaf_chunks_refine : LeafChunksRefine := by
  intro signer key leaves size hnew hl hs
  have hsk := keyRel_seedsOf signer hnew
  have hk := posRel_positionOf key hl
  obtain ⟨all, hall, hlen, hval⟩ := exists_ok_of_spec
    (fill_leaves_spec signer _ hsk key _ hk 0#usize leaves (by simp))
  have hlen' : all.val.length = leaves.val.length := hlen
  refine ⟨all, chunksOf size all.val, hall, by simp only [length_chunksOf, hlen'],
    flatten_chunksOf size hs _, ?_⟩
  intro i hi start chunk hstart hchunk
  have hiv : i < (chunksOf size leaves.val).length := by
    simpa only [length_chunksOf, hlen'] using hi
  have hlt : i * size < leaves.val.length :=
    chunk_start_lt size hs _ i (by rwa [length_chunksOf] at hiv)
  rw [getElem!_chunksOf size leaves.val i hiv] at hchunk
  have hclen : chunk.length = min size (leaves.val.length - i * size) := by
    simp only [Slice.length, hchunk, List.length_take, List.length_drop]
  have hbound := leaves.property
  obtain ⟨out, hout, holen, hoval⟩ := exists_ok_of_spec
    (fill_leaves_spec signer _ hsk key _ hk start chunk (by rw [hstart, hclen]; omega))
  refine ⟨out, hout, ?_⟩
  rw [getElem!_chunksOf size all.val i hi]
  have holen' : out.val.length = min size (leaves.val.length - i * size) := by
    rw [← hclen]; exact holen
  apply List.ext_getElem (by simp only [holen', List.length_take, List.length_drop, hlen'])
  intro j h1 h2
  have hj : j < chunk.length := by rw [hclen]; rw [holen'] at h1; exact h1
  have hjl : i * size + j < leaves.val.length := by
    rw [hclen] at hj
    omega
  apply node_injective
  have e1 := hoval j hj
  rw [getElem!_pos out.val j h1, hstart] at e1
  have e2 := hval (i * size + j) (by simpa using hjl)
  rw [getElem!_pos all.val _ (by rw [hlen']; exact hjl)] at e2
  simp only [show ((0#usize : Usize) : Nat) = 0 by simp, Nat.zero_add] at e2
  rw [e1, List.getElem_take, List.getElem_drop, e2]

end Refinement
