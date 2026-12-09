import Refinement.SignBytes

/-!
# Authentication paths

The sibling paths of the specification's trees, node by node: entry `j` of the path that
`subtree` returns is the sibling at height `j` of the selected leaf's ancestor, and
`prunedSubtree` continues with the derived siblings. `sign::write_path` in `src/sign.rs` writes
these nodes from the levels of a tree.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open Surface.Spec Bonsai.SpecLemmas
open zpq_blake2_160

/-! ## The specification's paths -/

/-- The index at height `j` of the ancestor of leaf `x` in the subtree of height `h` at index
`i`: bit `h` of `x` moves into the index. -/
theorem ancestor_succ (x h i j : Nat) :
    (i * 2 ^ (h + 1) + x % 2 ^ (h + 1)) / 2 ^ j =
      ((2 * i + x / 2 ^ h % 2) * 2 ^ h + x % 2 ^ h) / 2 ^ j := by
  congr 1
  rw [Nat.mod_pow_succ, Nat.pow_succ]
  ring

/-- The index at height `j` of a node whose index at the leaves has `r < 2^j` after `a · 2^j`. -/
theorem mul_pow_add_div (a j r : Nat) (hr : r < 2 ^ j) : (a * 2 ^ j + r) / 2 ^ j = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hr,
    Nat.zero_add]

/-- Entry `j` of the path of `subtree` is the sibling of the ancestor at height `j` of the leaf
that `x` selects. -/
theorem subtree_snd (leaf : Nat → Id Node) (parent : Nat → Nat → Node → Node → Id Node)
    (x h i j : Nat) (hj : j < h) :
    (subtree leaf parent x h i).run.2[j] =
      Roadmap.L3.node (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run) j
        ((i * 2 ^ h + x % 2 ^ h) / 2 ^ j ^^^ 1) := by
  induction h generalizing i with
  | zero => omega
  | succ h ih =>
    rw [subtree_succ]
    simp only [Id.run_bind, Id.run_pure]
    by_cases hbit : x / 2 ^ h % 2 = 0
    · simp only [hbit, ↓reduceIte]
      rw [Vector.getElem_push]
      by_cases hjh : j < h
      · simp only [hjh, ↓reduceDIte]
        rw [ih (2 * i) hjh, ancestor_succ x h i j, hbit]
        rfl
      · have hje : j = h := by omega
        subst hje
        simp only [Nat.lt_irrefl, ↓reduceDIte]
        rw [subtree_fst, ancestor_succ x j i j, hbit,
          mul_pow_add_div _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
        show _ = Roadmap.L3.node _ _ j (2 * i ^^^ 1)
        rw [Nat.xor_one_of_even (even_two_mul i)]
    · have hbit1 : x / 2 ^ h % 2 = 1 := by omega
      simp only [hbit, ↓reduceIte]
      rw [Vector.getElem_push]
      by_cases hjh : j < h
      · simp only [hjh, ↓reduceDIte]
        rw [ih (2 * i + 1) hjh, ancestor_succ x h i j, hbit1]
      · have hje : j = h := by omega
        subst hje
        simp only [Nat.lt_irrefl, ↓reduceDIte]
        rw [subtree_fst, ancestor_succ x j i j, hbit1,
          mul_pow_add_div _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _)),
          Nat.xor_one_of_odd (odd_two_mul_add_one i)]
        rfl

/-- Entry `j` of the path of `prunedSubtree` for a built leaf `x`: below the built height the
sibling in the tree over the built leaves, and from the built height the derived sibling. -/
theorem prunedSubtree_snd (leaf : Nat → Id Node) (parent : Nat → Nat → Node → Node → Id Node)
    (sibling : Nat → Id Node) (built x h j : Nat) (hb : built ≤ h) (hx : x < 2 ^ built)
    (hj : j < h) :
    (prunedSubtree leaf parent sibling built x h).run.2[j] =
      if j < built then
        Roadmap.L3.node (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run) j
          (x / 2 ^ j ^^^ 1)
      else (sibling j).run := by
  induction h, hb using Nat.le_induction with
  | base =>
    simp only [hj, ↓reduceIte]
    have e := subtree_snd leaf parent x built 0 j hj
    rw [Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hx] at e
    rw [← e]
    congr 3
    exact prunedSubtree_of_le leaf parent sibling built x (Nat.le_refl _)
  | succ h hb ih =>
    have e : (prunedSubtree leaf parent sibling built x (h + 1)).run.2 =
        (prunedSubtree leaf parent sibling built x h).run.2.push (sibling h).run := by
      rw [prunedSubtree_succ leaf parent sibling built x hb]
      rfl
    have e' : (prunedSubtree leaf parent sibling built x (h + 1)).run.2[j] =
        ((prunedSubtree leaf parent sibling built x h).run.2.push (sibling h).run)[j] := by
      congr 1
    rw [e', Vector.getElem_push]
    by_cases hjh : j < h
    · simp only [hjh, ↓reduceDIte]
      exact ih hjh
    · have hje : j = h := by omega
      subst hje
      have : ¬ j < built := by omega
      simp [this]

/-! ## `write_path` -/

/-- Flipping the low bit keeps an index below an even bound. -/
theorem xor_one_lt (n m : Nat) (h : n < 2 * m) : n ^^^ 1 < 2 * m := by
  rcases Nat.even_or_odd n with he | ho
  · rw [Nat.xor_one_of_even he]
    obtain ⟨c, rfl⟩ := he
    omega
  · rw [Nat.xor_one_of_odd ho]
    omega

/-- Node `j` of the authentication path of a built leaf `x` in the tree of `p`. -/
def pathNode (k : Seeds) (p : Position) (built x j : Nat) : Node :=
  if j < built then
    Roadmap.L3.node (fun i => Id.run (xmssLeaf Hashes.blake2 k p i))
      (fun h i L R => Id.run (treeParent Hashes.blake2 k.S p h i L R)) j (x / 2 ^ j ^^^ 1)
  else Id.run (derivedSibling Hashes.blake2 k.S k.skPrf p j)

/-- The loop of `sign::write_path`, from a state that holds the first siblings. -/
theorem write_path_loop_spec (k : Seeds) (p : Position) (built full : Nat)
    (levels : alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 20#usize))) (leaf : U32)
    (out : Slice U8) (height : Usize)
    (hlen : levels.val.length = full + 1) (hfull : full ≤ 16)
    (hlow : LowerLevels k p built full levels.val) (hx : leaf.val < 2 ^ built)
    (hout : out.length = 20 * full) (hh : height.val ≤ full)
    (hinv : ∀ j < height.val, nodeAt (ofSlice out) (20 * j) = pathNode k p built leaf.val j) :
    sign.write_path_loop levels leaf out height ⦃ r =>
      r.length = 20 * full ∧
      ∀ j < full, nodeAt (ofSlice r) (20 * j) = pathNode k p built leaf.val j ⦄ := by
  unfold sign.write_path_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Slice U8 × Usize) => full - q.2.val)
    (inv := fun (q : Slice U8 × Usize) => q.1.length = 20 * full ∧ q.2.val ≤ full ∧
      ∀ j < q.2.val, nodeAt (ofSlice q.1) (20 * j) = pathNode k p built leaf.val j)
  · rintro ⟨out, height⟩ ⟨hout, hh, hinv⟩
    simp only at hout hh hinv ⊢
    unfold sign.write_path_loop.body
    simp only [global_simps]
    have hll : levels.len.val = full + 1 := by simp [hlen]
    step as ⟨i, hi⟩
    by_cases hlt : i < levels.len
    · simp only [hlt, ↓reduceIte]
      have hlt' : height.val < full := by scalar_tac
      step as ⟨v, hv⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      have hv' : v = levels.val[height.val]! := by
        rw [hv, getElem!_pos levels.val _ (by omega)]
      have hi4v : i4.val = leaf.val / 2 ^ height.val ^^^ 1 := by
        have h3 : i3.val < 2 ^ 32 := by scalar_tac
        have hsz : (2 : Nat) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
          Nat.pow_le_pow_right (by decide) (by
            have := System.Platform.numBits_eq
            simp only [UScalarTy.Usize_numBits_eq]
            omega)
        rw [hi4, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by omega), hi3, UScalar.val_xor, hi2,
          Nat.shiftRight_eq_div_pow]
        rfl
      have hidx : i4.val < v.val.length ∧ node v.val[i4.val]! =
          pathNode k p built leaf.val height.val := by
        rw [hi4v, hv']
        by_cases hhb : height.val < built
        · obtain ⟨hl, hn⟩ := hlow.1 height.val hhb
          have hdiv : leaf.val / 2 ^ height.val < 2 ^ (built - height.val) := by
            apply Nat.div_lt_of_lt_mul
            rw [← Nat.pow_add]
            rwa [show height.val + (built - height.val) = built by omega]
          have hlt2 : leaf.val / 2 ^ height.val ^^^ 1 < 2 ^ (built - height.val) := by
            obtain ⟨m, hm⟩ : ∃ m, built - height.val = m + 1 := ⟨built - height.val - 1, by omega⟩
            rw [hm, Nat.pow_succ, Nat.mul_comm] at hdiv ⊢
            exact xor_one_lt _ _ hdiv
          refine ⟨by rw [hl]; exact hlt2, ?_⟩
          rw [hn _ hlt2, pathNode]
          simp only [hhb, ↓reduceIte]
        · obtain ⟨a, b, hab, ha, hbb⟩ := hlow.2 height.val (by omega) hlt'
          have hz : leaf.val / 2 ^ height.val = 0 :=
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
          rw [hz, hab, pathNode]
          simp only [hhb, ↓reduceIte]
          exact ⟨by simp, by rw [← hbb]; rfl⟩
      step as ⟨sibling, hsibling⟩
      step*
      · have h20 : s1.length = 20 := by rw [s1_post]; simp
        rw [s_post1, h20]
        omega
      have hsib : node sibling = pathNode k p built leaf.val height.val := by
        rw [hsibling, ← hidx.2, getElem!_pos v.val _ hidx.1]
      have hval : (index_mut_back s2).val = out.val.setSlice! i5.val sibling.val := by
        rw [s_post2, s2_post, s1_post, Slice.setSlice!_val, Std.Array.val_to_slice]
      have hol : out.val.length = 20 * full := hout
      have hi5 : i5.val = 20 * height.val := by omega
      refine ⟨?_, by omega, ?_, by omega⟩
      · show (index_mut_back s2).val.length = 20 * full
        rw [hval, List.length_setSlice!, hol]
      · intro j hj
        show nodeAt (ofList (index_mut_back s2).val) _ = _
        rw [hval]
        by_cases hje : j = height.val
        · subst hje
          have e := nodeAt_setSlice_inside out.val sibling.val i5.val 0 (by scalar_tac)
            (by scalar_tac)
          rw [Nat.add_zero] at e
          rw [← hi5, e, nodeAt_node, hsib]
        · rw [nodeAt_setSlice_before _ _ _ _ (by omega) (by omega)]
          exact hinv j (by omega)
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have he : height.val = full := by scalar_tac
      exact ⟨hout, fun j hj => hinv j (by omega)⟩
  · exact ⟨hout, hh, hinv⟩

/-- `sign::write_path` writes the authentication path of a built leaf from the levels of a
tree and returns the root, the node of the top level. -/
theorem write_path_spec (k : Seeds) (p : Position) (built full : Nat)
    (levels : alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 20#usize))) (leaf : U32)
    (out : Slice U8) (x : Std.Array U8 20#usize)
    (hlen : levels.val.length = full + 1) (hfull : full ≤ 16)
    (htop : (levels.val[full]!).val = [x])
    (hlow : LowerLevels k p built full levels.val) (hx : leaf.val < 2 ^ built)
    (hout : out.length = 20 * full) :
    sign.write_path levels leaf out ⦃ root r =>
      root = x ∧ r.length = 20 * full ∧
      ∀ j < full, nodeAt (ofSlice r) (20 * j) = pathNode k p built leaf.val j ⦄ := by
  unfold sign.write_path sign.root
  step with write_path_loop_spec k p built full levels leaf out 0#usize hlen hfull hlow hx
    hout (by simp) (by simp) as ⟨out1, hout1, hpath⟩
  have hll : levels.len.val = full + 1 := by simp [hlen]
  step as ⟨i1, hi1⟩
  step as ⟨v, hv⟩
  have hv' : v.val = [x] := by
    rw [hv, ← htop, getElem!_pos levels.val _ (by omega)]
    congr 2
    omega
  have hvl : v.val.length = 1 := by rw [hv']; rfl
  step as ⟨a, ha⟩
  refine ⟨?_, hout1, hpath⟩
  rw [ha]
  simp [hv']

end Refinement
