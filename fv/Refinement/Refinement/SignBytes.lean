import Refinement.SignFors

/-!
# The bytes that the signer writes

The fields of a signature as `sign::wots_sign`, `sign::write_path` and `sign::fors_sign` in
`src/sign.rs` write them into the signature buffer.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open Surface.Spec Bonsai.SpecLemmas
open zpq_blake2_160

/-! ## Writing a field into a buffer -/

/-- Writing at offset `i` keeps the bytes before `i`. -/
theorem take_setSlice {α : Type} (l x : List α) (i : Nat) (h : i ≤ l.length) :
    (l.setSlice! i x).take i = l.take i := by
  simp [List.setSlice!, List.length_take, Nat.min_eq_left h]

/-- Writing `x` at offset `i` puts `x` at offset `i`. -/
theorem drop_take_setSlice {α : Type} (l x : List α) (i : Nat) (h : i + x.length ≤ l.length) :
    ((l.setSlice! i x).drop i).take x.length = x := by
  have h1 : min x.length (l.length - i) = x.length := by omega
  simp [List.setSlice!, h1, List.length_take, Nat.min_eq_left (by omega : i ≤ l.length)]

/-- Writing at offset `i` keeps the first `n ≤ i` bytes. -/
theorem take_setSlice_le {α : Type} (l x : List α) (i n : Nat) (h : i ≤ l.length) (hn : n ≤ i) :
    (l.setSlice! i x).take n = l.take n := by
  have e := congrArg (List.take n) (take_setSlice l x i h)
  simpa [List.take_take, Nat.min_eq_left hn] using e

/-- A node before a written field is kept. -/
theorem nodeAt_setSlice_before (l x : List U8) (i off : Nat) (hi : i ≤ l.length)
    (h : off + 20 ≤ i) :
    nodeAt (ofList (l.setSlice! i x)) off = nodeAt (ofList l) off := by
  rw [← nodeAt_take _ i off h, take_setSlice l x i hi, nodeAt_take _ i off h]

/-- A node inside a written field is the node of the field. -/
theorem nodeAt_setSlice_inside (l x : List U8) (i j : Nat) (h : i + x.length ≤ l.length)
    (hj : j + 20 ≤ x.length) :
    nodeAt (ofList (l.setSlice! i x)) (i + j) = nodeAt (ofList x) j := by
  rw [← nodeAt_drop, ← nodeAt_take _ x.length j hj, drop_take_setSlice l x i h]

/-- A Rust node is the node at offset 0 of its bytes. -/
theorem nodeAt_node (a : Std.Array U8 20#usize) : nodeAt (ofList a.val) 0 = node a :=
  (node_eq_nodeAt a a.val 0 (by simp)).symm

/-- The loop of `sign::wots_sign`, from a state that holds the first chain values. -/
theorem wots_sign_loop_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (p : Position) (hk : PosRel key p)
    (digits : Std.Array U32 53#usize) (out : Std.Array U8 1064#usize) (chain : Usize)
    (hc : chain.val ≤ 53)
    (hinv : ∀ j < chain.val, nodeAt (ofArray out) (4 + 20 * j) =
      Id.run (otsChainValue Hashes.blake2 k p j digits.val[j]!.val)) :
    sign.wots_sign_loop signer key digits out chain ⦃ r =>
      r.val.take 4 = out.val.take 4 ∧ ∀ j < 53, nodeAt (ofArray r) (4 + 20 * j) =
        Id.run (otsChainValue Hashes.blake2 k p j digits.val[j]!.val) ⦄ := by
  unfold sign.wots_sign_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Std.Array U8 1064#usize × Usize) => 53 - q.2.val)
    (inv := fun (q : Std.Array U8 1064#usize × Usize) => q.2.val ≤ 53 ∧
      q.1.val.take 4 = out.val.take 4 ∧
      ∀ j < q.2.val, nodeAt (ofArray q.1) (4 + 20 * j) =
        Id.run (otsChainValue Hashes.blake2 k p j digits.val[j]!.val))
  · rintro ⟨out', chain⟩ ⟨hc, h4, hinv⟩
    simp only at hc h4 hinv ⊢
    unfold sign.wots_sign_loop.body
    simp only [wots_chains, bind_ok, global_simps]
    by_cases hlt : chain < 53#usize
    · simp only [hlt, ↓reduceIte]
      have hlt' : chain.val < 53 := by scalar_tac
      step*
      have hs20 : s.len = 20#usize := by scalar_tac
      simp only [core.array.TryFromMutArraySlice.try_from, hs20, ↓reduceDIte, bind_ok,
        core.result.Result.unwrap.mut]
      step as ⟨digit, hdigit⟩
      step with secret_chain_spec signer k hsk key p hk chain digit _ as ⟨value1, hvalue1⟩
      step as ⟨chain1, hchain1⟩
      have hsl : value1.length = s.length := by rw [s_post1]; scalar_tac
      have hst : start.val = 4 + 20 * chain.val := by scalar_tac
      have hback : (index_mut_back
          (if value1.length = s.length then Slice.from value1.val (by scalar_tac) else s)).val =
          out'.val.setSlice! start.val value1.val := by
        rw [s_post2]
        simp [hsl]
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [hback, take_setSlice_le _ _ _ _ (by scalar_tac) (by omega)]
        exact h4
      · intro j hj
        show nodeAt (ofList _) _ = _
        rw [hback]
        by_cases hje : j = chain.val
        · subst hje
          have e := nodeAt_setSlice_inside out'.val value1.val start.val 0 (by scalar_tac)
            (by scalar_tac)
          rw [Nat.add_zero] at e
          rw [← hst, e, nodeAt_node, hvalue1, hdigit, getElem!_pos digits.val _ (by scalar_tac)]
        · rw [nodeAt_setSlice_before _ _ _ _ (by scalar_tac) (by omega)]
          exact hinv j (by omega)
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have h53 : chain.val = 53 := by scalar_tac
      exact ⟨h4, fun j hj => hinv j (by omega)⟩
  · exact ⟨hc, rfl, hinv⟩

/-- `sign::wots_sign` writes the counter and the 53 chain values of a one-time signature: chain
`j` at the step of digit `j`. -/
theorem wots_sign_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (p : Position) (hk : PosRel key p) (counter : U32)
    (digits : Std.Array U32 53#usize) (out : Std.Array U8 1064#usize) :
    sign.wots_sign signer key counter digits out ⦃ r =>
      ofList (r.val.take 4) = be32 (u32 counter) ∧
      ∀ j < 53, nodeAt (ofArray r) (4 + 20 * j) =
        Id.run (otsChainValue Hashes.blake2 k p j digits.val[j]!.val) ⦄ := by
  unfold sign.wots_sign
  simp only [global_simps]
  step*
  apply WP.spec_mono (wots_sign_loop_spec signer k hsk key p hk digits (index_mut_back s2) 0#usize
    (by simp) (by simp))
  rintro r ⟨h4, hnodes⟩
  refine ⟨?_, hnodes⟩
  have hw : (index_mut_back s2).val.take 4 = a.val := by
    have e := drop_take_setSlice out.val a.val 0 (by scalar_tac)
    rw [s_post2, s2_post, s1_post]
    simpa using e
  rw [h4, hw, a_post, be32_bytes]

end Refinement
