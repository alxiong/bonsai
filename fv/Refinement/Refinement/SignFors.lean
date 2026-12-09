import Refinement.Tree

/-!
# Refinement of the signer's FORS signature

`sign::fors_sign` in `src/sign.rs` builds each of the eighteen FORS trees one leaf at a time
(`SigningKey::fors_tree`), holding one waiting left node per height. This file proves that the
root it computes for each tree is the root of the specification's tree, and that the public key
it returns is the FORS public key of the specification.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open Surface.Spec Bonsai.SpecLemmas
open zpq_blake2_160

/-! ## Leaf counts

The streamed tree is a binary counter over the leaves done. These lemmas are about the leaf
`l < 1024` being added and the height `h ≤ 10` that the carry has reached: the low `h` bits of
`l` are ones. -/

/-- The carry stops at height `h`, where bit `h` of `l` is zero: `l + 1` has bit `h` set, no bit
below it, and the bits of `l` above it. -/
theorem carry_stop (l h : Nat) (hh : h < 10) (hl : l < 1024) (hlow : l % 2 ^ h = 2 ^ h - 1)
    (hbit : l / 2 ^ h % 2 = 0) :
    (l + 1) / 2 ^ h = l / 2 ^ h + 1 ∧ l + 1 ≠ 1024 ∧
      (∀ j < h, (l + 1) / 2 ^ j % 2 = 0) ∧ (∀ j, h < j → j < 10 → (l + 1) / 2 ^ j = l / 2 ^ j) := by
  obtain ⟨f, rfl⟩ : ∃ f : Fin 10, f.val = h := ⟨⟨h, hh⟩, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases f <;> simp at hlow hbit ⊢ <;> omega
  · fin_cases f <;> simp at hlow hbit ⊢ <;> omega
  · intro j hj
    obtain ⟨g, rfl⟩ : ∃ g : Fin 10, g.val = j := ⟨⟨j, by omega⟩, rfl⟩
    fin_cases f <;> fin_cases g <;> simp at hlow hbit hj ⊢ <;> omega
  · intro j hj hj'
    obtain ⟨g, rfl⟩ : ∃ g : Fin 10, g.val = j := ⟨⟨j, hj'⟩, rfl⟩
    fin_cases f <;> fin_cases g <;> simp at hlow hbit hj ⊢ <;> omega

/-- The carry continues at height `h`, where bit `h` of `l` is one: the low `h + 1` bits of `l`
are ones, and the node above has the halved index. -/
theorem carry_step (l h t : Nat) (hh : h < 10) (hlow : l % 2 ^ h = 2 ^ h - 1)
    (hbit : l / 2 ^ h % 2 = 1) :
    l % 2 ^ (h + 1) = 2 ^ (h + 1) - 1 ∧ l / 2 ^ h / 2 = l / 2 ^ (h + 1) ∧
      2 * (1024 * t / 2 ^ (h + 1) + l / 2 ^ (h + 1)) + 1 = 1024 * t / 2 ^ h + l / 2 ^ h := by
  obtain ⟨f, rfl⟩ : ∃ f : Fin 10, f.val = h := ⟨⟨h, hh⟩, rfl⟩
  fin_cases f <;> simp at hlow hbit ⊢ <;> omega

/-- The carry reaches the root after the last leaf. -/
theorem carry_root (l t : Nat) (hl : l < 1024) (hlow : l % 2 ^ 10 = 2 ^ 10 - 1) :
    l + 1 = 1024 ∧ 1024 * t / 2 ^ 10 + l / 2 ^ 10 = t ∧ ∀ j < 10, (l + 1) / 2 ^ j % 2 = 0 := by
  refine ⟨by omega, by omega, ?_⟩
  intro j hj
  obtain ⟨g, rfl⟩ : ∃ g : Fin 10, g.val = j := ⟨⟨j, hj⟩, rfl⟩
  have : l = 1023 := by omega
  subst this
  fin_cases g <;> simp

/-- A sibling that is not the node of leaf `l` at height `h` is complete after `l + 1` leaves
only if it was complete after `l` leaves. -/
theorem path_step (c l h : Nat) (hh : h < 10) (hne : l / 2 ^ h ≠ c)
    (hb : (c + 1) * 2 ^ h ≤ l + 1) : (c + 1) * 2 ^ h ≤ l := by
  obtain ⟨f, rfl⟩ : ∃ f : Fin 10, f.val = h := ⟨⟨h, hh⟩, rfl⟩
  fin_cases f <;> simp at hne hb ⊢ <;> omega

/-- When the carry stops at height `h`, no node above `h` is completed by leaf `l`. -/
theorem path_stop (c l h j : Nat) (hh : h < j) (hj : j < 10) (hlow : l % 2 ^ h = 2 ^ h - 1)
    (hbit : l / 2 ^ h % 2 = 0) (hb : (c + 1) * 2 ^ j ≤ l + 1) : (c + 1) * 2 ^ j ≤ l := by
  obtain ⟨f, rfl⟩ : ∃ f : Fin 10, f.val = h := ⟨⟨h, by omega⟩, rfl⟩
  obtain ⟨g, rfl⟩ : ∃ g : Fin 10, g.val = j := ⟨⟨j, hj⟩, rfl⟩
  fin_cases f <;> fin_cases g <;> simp at hh hlow hbit hb ⊢ <;> omega

/-! ## One FORS tree -/

/-- `SigningKey::fors_secret` writes the FORS secret at an absolute leaf index. -/
@[step]
theorem fors_secret_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (p : Position) (hk : PosRel key p) (index : U32)
    (secret : Std.Array U8 20#usize) :
    sign.SigningKey.fors_secret signer key index secret ⦃ r =>
      node r = Id.run (forsSecret Hashes.blake2 k p index.val) ⦄ := by
  unfold sign.SigningKey.fors_secret
  have hS := hsk.hashes
  step with Position.address_spec key p hk
  step with Hashes.f_spec signer.hashes k.S hS address _ address_post
  rw [r_post]
  simp [forsSecret, Position.forsSecret, hk.leaf, toUInt32_val, addrType, hsk.skSeed]

/-- The node at height `h` and absolute index `i` of the FORS instance at `p` for the seeds `k`:
the node of the full tree over the FORS leaves, with H at type 3. -/
def forsNodeOf (k : Seeds) (p : Position) (h i : Nat) : Node :=
  Roadmap.L3.node (fun x => Id.run (forsLeafNode Hashes.blake2 k p x))
    (fun h i L R => Id.run (forsParent Hashes.blake2 k.S p h i L R)) h i

/-- The waiting nodes after `n` leaves of the tree whose first leaf is `first`: at every height
`h` where bit `h` of `n` is set, the left node that waits for its right sibling. -/
def Waiting (k : Seeds) (p : Position) (first n : Nat)
    (waiting : Std.Array (Std.Array U8 20#usize) 10#usize) : Prop :=
  ∀ h < 10, n / 2 ^ h % 2 = 1 →
    node waiting.val[h]! = forsNodeOf k p h (first / 2 ^ h + n / 2 ^ h - 1)

/-- The index, in a tree, of the sibling at height `j` on the path of the leaf `chosen`. -/
def sibIdx (chosen j : Nat) : Nat := chosen / 2 ^ j ^^^ 1

/-- The siblings of the leaf `chosen` that are complete: below the height `h` of the carry
after `l + 1` leaves, and from `h` after `l` leaves. Entry `j` of the path is then the node at
height `j` and index `sibIdx chosen j` of the tree whose first leaf is `first`. -/
def PathAt (k : Seeds) (p : Position) (first chosen l h : Nat)
    (path : Std.Array (Std.Array U8 20#usize) 10#usize) : Prop :=
  ∀ j < 10, (sibIdx chosen j + 1) * 2 ^ j ≤ (if j < h then l + 1 else l) →
    node path.val[j]! = forsNodeOf k p j (first / 2 ^ j + sibIdx chosen j)

/-- The inner loop of `SigningKey::fors_tree` for leaf `l`, from the carry at height `height`:
it leaves the waiting nodes and the complete siblings of `l + 1` leaves, and after the last leaf
the root of the tree. -/
theorem fors_tree_carry_spec (hashes : hash.Hashes) (k : Seeds) (hS : HashesRel hashes k.S)
    (key : hash.Position) (p : Position) (hk : PosRel key p) (first chosen : U32) (t : Nat)
    (ht : t < 18) (hfirst : first.val = 1024 * t) (l : Nat) (hl : l < 1024)
    (path waiting : Std.Array (Std.Array U8 20#usize) 10#usize)
    (tree_root nd : Std.Array U8 20#usize) (height : Usize) (index : U32)
    (hW : Waiting k p first.val l waiting) (hh : height.val ≤ 10)
    (hidx : index.val = l / 2 ^ height.val) (hlow : l % 2 ^ height.val = 2 ^ height.val - 1)
    (hnd : node nd = forsNodeOf k p height.val
      (first.val / 2 ^ height.val + l / 2 ^ height.val))
    (hP : PathAt k p first.val chosen.val l height.val path) :
    sign.SigningKey.fors_tree_loop0_loop0 hashes key first chosen path waiting tree_root nd
      height index ⦃ path' waiting' root' =>
      Waiting k p first.val (l + 1) waiting' ∧
      (l + 1 = 1024 → node root' = forsNodeOf k p 10 t) ∧
      PathAt k p first.val chosen.val (l + 1) 0 path' ⦄ := by
  unfold sign.SigningKey.fors_tree_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : Std.Array (Std.Array U8 20#usize) 10#usize × Std.Array U8 20#usize ×
      Usize × U32) => 10 - q.2.2.1.val)
    (inv := fun (q : Std.Array (Std.Array U8 20#usize) 10#usize × Std.Array U8 20#usize ×
      Usize × U32) =>
      q.2.2.1.val ≤ 10 ∧ q.2.2.2.val = l / 2 ^ q.2.2.1.val ∧
      l % 2 ^ q.2.2.1.val = 2 ^ q.2.2.1.val - 1 ∧
      node q.2.1 = forsNodeOf k p q.2.2.1.val
        (first.val / 2 ^ q.2.2.1.val + l / 2 ^ q.2.2.1.val) ∧
      PathAt k p first.val chosen.val l q.2.2.1.val q.1)
  · rintro ⟨path, nd, height, index⟩ ⟨hh, hidx, hlow, hnd, hP⟩
    simp only at hh hidx hlow hnd hP ⊢
    unfold sign.SigningKey.fors_tree_loop0_loop0.body
    simp only [global_simps]
    by_cases h10 : height = 10#usize
    · simp only [h10, ↓reduceIte, WP.spec_ok]
      have h10v : height.val = 10 := by rw [h10]; rfl
      rw [h10v] at hlow hnd
      obtain ⟨e1, e2, e3⟩ := carry_root l t hl hlow
      refine ⟨fun h hh' hbit => ?_, fun _ => ?_, fun j hj hb => ?_⟩
      · rw [e3 h hh'] at hbit
        omega
      · rw [hnd, hfirst, e2]
      · refine hP j hj ?_
        rw [h10v]
        simpa [hj] using hb
    · simp only [h10, ↓reduceIte]
      have hlt : height.val < 10 := by
        have : height.val ≠ 10 := fun e => h10 (by scalar_tac)
        omega
      step
      step
      have hi1 : i1.val = sibIdx chosen.val height.val := by
        rw [i1_post, UScalar.val_xor, i_post, Nat.shiftRight_eq_div_pow]
        rfl
      apply WP.spec_bind
        (Pₘ := fun path1 => PathAt k p first.val chosen.val l (height.val + 1) path1)
      · by_cases hidx1 : index = i1
        · simp only [hidx1, ↓reduceIte]
          step as ⟨path1, hpath1⟩
          intro j hj hb
          rw [hpath1, Std.Array.set_val_eq]
          by_cases hje : j = height.val
          · subst hje
            rw [getElem!_set_self _ _ _ (by scalar_tac), hnd, ← hi1, ← hidx1, hidx]
          · rw [getElem!_set_ne _ _ _ _ (by omega)]
            refine hP j hj ?_
            by_cases hjh : j < height.val
            · simpa [hjh, show j < height.val + 1 by omega] using hb
            · simpa [hjh, show ¬ j < height.val + 1 by omega] using hb
        · simp only [hidx1, ↓reduceIte]
          refine (WP.spec_ok _).mpr fun j hj hb => hP j hj ?_
          by_cases hje : j = height.val
          · subst hje
            have hne : l / 2 ^ height.val ≠ sibIdx chosen.val height.val := by
              intro e
              apply hidx1
              have : index.val = i1.val := by rw [hidx, hi1, e]
              scalar_tac
            simp only [Nat.lt_irrefl, ↓reduceIte]
            exact path_step _ _ _ hlt hne (by simpa using hb)
          · by_cases hjh : j < height.val
            · simpa [hjh, show j < height.val + 1 by omega] using hb
            · simpa [hjh, show ¬ j < height.val + 1 by omega] using hb
      intro path1 hP1
      step
      have hi2 : i2.val = l / 2 ^ height.val % 2 := by
        rw [i2_post, UScalar.val_and, hidx]
        exact Nat.and_one_is_mod _
      by_cases hz : i2 = 0#u32
      · simp only [hz, ↓reduceIte]
        have hbit : l / 2 ^ height.val % 2 = 0 := by rw [← hi2, hz]; rfl
        obtain ⟨c1, c2, c3, c4⟩ := carry_stop l height.val hlt hl hlow hbit
        step
        have hav : a.val = waiting.val.set height.val nd := by
          rw [a_post, Std.Array.set_val_eq]
        refine ⟨fun j hj hb => ?_, fun e => absurd e c2, fun j hj hb => hP1 j hj ?_⟩
        · rw [hav]
          rcases Nat.lt_trichotomy j height.val with hjl | hje | hjg
          · rw [c3 j hjl] at hb
            omega
          · subst hje
            rw [getElem!_set_self _ _ _ (by scalar_tac), hnd, c1]
            rfl
          · rw [getElem!_set_ne _ _ _ _ (by omega)]
            rw [c4 j hjg hj] at hb ⊢
            exact hW j hj hb
        · have hb' : (sibIdx chosen.val j + 1) * 2 ^ j ≤ l + 1 := by simpa using hb
          by_cases hjh : j < height.val + 1
          · simpa [hjh] using hb'
          · simp only [hjh, ↓reduceIte]
            exact path_stop _ _ _ _ (by omega) hj hlow hbit hb'
      · simp only [hz, ↓reduceIte]
        have hbit : l / 2 ^ height.val % 2 = 1 := by
          have : i2.val ≠ 0 := fun e => hz (by scalar_tac)
          omega
        obtain ⟨c1, c2, c3⟩ := carry_step l height.val t hlt hlow hbit
        have hfb : first.val ≤ 17408 := by omega
        have hib : index.val ≤ 1023 := by
          rw [hidx]
          exact Nat.le_trans (Nat.div_le_self _ _) (by omega)
        step
        step
        step
        step
        have hi4 : i4.val ≤ first.val := by rw [i4_post]; exact Nat.shiftRight_le _ _
        have hi1 : index1.val ≤ index.val := by rw [index1_post]; exact Nat.shiftRight_le _ _
        step
        step with Position.fors_node_spec key p hk i3 i5
        step
        step
        step with Hashes.h_spec hashes k.S hS a _ a_post a1 nd
        have hh1 : height1.val = height.val + 1 := height1_post
        refine ⟨by omega, ?_, by rw [hh1]; exact c1, ?_, by rw [hh1]; exact hP1, by omega⟩
        · rw [index1_post, hidx, hh1, Nat.shiftRight_eq_div_pow, Nat.pow_one]
          exact c2
        · have hi5 : i5.val = first.val / 2 ^ (height.val + 1) + l / 2 ^ (height.val + 1) := by
            rw [i5_post, i4_post, index1_post, hidx, hh1, Nat.shiftRight_eq_div_pow,
              Nat.shiftRight_eq_div_pow, Nat.pow_one, c2]
          have hi3 : i3.val = height.val + 1 := by
            rw [i3_post, UScalar.cast_val_eq, hh1]
            simp only [UScalarTy.U32_numBits_eq]
            omega
          have ha1 : node a1 = forsNodeOf k p height.val
              (2 * (first.val / 2 ^ (height.val + 1) + l / 2 ^ (height.val + 1))) := by
            have hw := hW height.val hlt hbit
            have hi6 : i6.val = height.val := by omega
            rw [getElem!_pos waiting.val _ (by scalar_tac)] at hw
            have e : a1 = waiting.val[height.val]'(by scalar_tac) := by
              rw [a1_post]
              simp only [hi6]
            rw [e, hw, hfirst]
            congr 1
            omega
          have hnd' : node nd = forsNodeOf k p height.val
              (2 * (first.val / 2 ^ (height.val + 1) + l / 2 ^ (height.val + 1)) + 1) := by
            rw [hnd, hfirst, c3]
          rw [node1_post, hh1, hi3, hi5, ha1, hnd']
          rfl
  · exact ⟨hh, hidx, hlow, hnd, hP⟩

/-- The outer loop of `SigningKey::fors_tree`, from a state that holds the waiting nodes of the
leaves done: after the last leaf, `tree_root` is the root of the tree. -/
theorem fors_tree_loop_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (p : Position) (hk : PosRel key p) (first chosen : U32) (t : Nat)
    (ht : t < 18) (hfirst : first.val = 1024 * t) (iter : core.ops.range.Range U32)
    (secret : Std.Array U8 20#usize) (path waiting : Std.Array (Std.Array U8 20#usize) 10#usize)
    (tree_root : Std.Array U8 20#usize) (hend : iter.end.val = 1024)
    (hstart : iter.start.val ≤ 1024) (hW : Waiting k p first.val iter.start.val waiting)
    (hroot : iter.start.val = 1024 → node tree_root = forsNodeOf k p 10 t)
    (hP : PathAt k p first.val chosen.val iter.start.val 0 path) :
    sign.SigningKey.fors_tree_loop0 iter signer key first chosen secret path waiting tree_root
      ⦃ _ path' root => node root = forsNodeOf k p 10 t ∧
        PathAt k p first.val chosen.val 1024 0 path' ⦄ := by
  unfold sign.SigningKey.fors_tree_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range U32 × Std.Array U8 20#usize ×
      Std.Array (Std.Array U8 20#usize) 10#usize × Std.Array (Std.Array U8 20#usize) 10#usize ×
      Std.Array U8 20#usize) => 1024 - q.1.start.val)
    (inv := fun (q : core.ops.range.Range U32 × Std.Array U8 20#usize ×
      Std.Array (Std.Array U8 20#usize) 10#usize × Std.Array (Std.Array U8 20#usize) 10#usize ×
      Std.Array U8 20#usize) =>
      q.1.end.val = 1024 ∧ q.1.start.val ≤ 1024 ∧ Waiting k p first.val q.1.start.val q.2.2.2.1 ∧
      (q.1.start.val = 1024 → node q.2.2.2.2 = forsNodeOf k p 10 t) ∧
      PathAt k p first.val chosen.val q.1.start.val 0 q.2.2.1)
  · rintro ⟨it, secret, path, waiting, tree_root⟩ ⟨hend, hstart, hW, hroot, hP⟩
    simp only at hend hstart hW hroot hP ⊢
    unfold sign.SigningKey.fors_tree_loop0.body
    have hS := hsk.hashes
    step
    by_cases hlt : it.start.val < it.end.val
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      simp only
      have hfb : first.val ≤ 17408 := by omega
      step as ⟨i, hi⟩
      step with fors_secret_spec signer k hsk key p hk i secret as ⟨secret1, hsecret1⟩
      step with Position.fors_node_spec key p hk 0#u32 i as ⟨a, ha⟩
      step with Hashes.f_spec signer.hashes k.S hS a _ ha secret1 as ⟨nd, hnd⟩
      step with fors_tree_carry_spec signer.hashes k hS key p hk first chosen t ht hfirst
        it.start.val (by omega) path waiting tree_root nd 0#usize it.start hW (by simp)
        (by simp) (by simp [Nat.mod_one]) (by
          rw [hnd, hsecret1, hi]
          simp [forsNodeOf, forsLeafNode, forsLeaf])
        hP as ⟨path1, waiting1, root1, hW1, hroot1, hP1⟩
      refine ⟨by rw [o_post1]; exact hend, by omega, ?_, ?_, ?_, by omega⟩
      · rw [hst]
        exact hW1
      · intro e
        exact hroot1 (by omega)
      · rw [hst]
        exact hP1
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      simp only [WP.spec_ok]
      have he : it.start.val = 1024 := by omega
      rw [← he]
      exact ⟨hroot he, hP⟩
  · exact ⟨hend, hstart, hW, hroot, hP⟩

/-- Flipping the low bit keeps an index below an even bound. -/
theorem xor_one_lt (n m : Nat) (h : n < 2 * m) : n ^^^ 1 < 2 * m := by
  rcases Nat.even_or_odd n with he | ho
  · rw [Nat.xor_one_of_even he]
    obtain ⟨c, rfl⟩ := he
    omega
  · rw [Nat.xor_one_of_odd ho]
    omega

/-- Every sibling on the path of a leaf below 1024 is complete after 1024 leaves. -/
theorem sib_bound (chosen j : Nat) (hc : chosen < 1024) (hj : j < 10) :
    (sibIdx chosen j + 1) * 2 ^ j ≤ 1024 := by
  have hx : sibIdx chosen j < 2 * 2 ^ (9 - j) := by
    apply xor_one_lt
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add,
      show j + 1 + (9 - j) = 10 by omega]
    exact hc
  obtain ⟨g, rfl⟩ : ∃ g : Fin 10, g.val = j := ⟨⟨j, hj⟩, rfl⟩
  generalize sibIdx chosen g.val = c at hx ⊢
  fin_cases g <;> simp at hx ⊢ <;> omega

/-- `SigningKey::fors_tree` returns the root of the FORS tree `t`, whose first leaf has the
absolute index `1024 t`, and the siblings of the leaf `chosen` of that tree. -/
@[step]
theorem fors_tree_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (p : Position) (hk : PosRel key p) (first chosen : U32) (t : Nat)
    (ht : t < 18) (hfirst : first.val = 1024 * t) (hc : chosen.val < 1024)
    (secret : Std.Array U8 20#usize) :
    sign.SigningKey.fors_tree signer key first chosen secret ⦃ r =>
      node r.1.1 = forsNodeOf k p 10 t ∧
      ∀ j < 10, node r.1.2.val[j]! =
        forsNodeOf k p j (first.val / 2 ^ j + sibIdx chosen.val j) ⦄ := by
  unfold sign.SigningKey.fors_tree
  simp only [global_simps]
  step as ⟨i, hi⟩
  have hi' : i.val = 1024 := by simp [hi, U32.size_eq]
  step with fors_tree_loop_spec signer k hsk key p hk first chosen t ht hfirst
    { start := 0#u32, «end» := i } secret _ _ _ hi' (by simp)
    (fun h _ hb => by simp at hb) (fun e => by simp at e)
    (fun j hj hb => by simp at hb)
    as ⟨secret1, path1, root1, hroot, hpath⟩
  refine ⟨hroot, fun j hj => hpath j hj ?_⟩
  simpa using sib_bound chosen.val j hc hj

/-! ## The eighteen trees -/

/-- The loop of `sign::fors_sign` that writes the ten siblings of one proof, from a state that
holds the first ones: it keeps the bytes before them. -/
theorem fors_path_loop_spec (out : Std.Array U8 3960#usize)
    (path : Std.Array (Std.Array U8 20#usize) 10#usize) (proof height : Usize)
    (hp : proof.val + 220 ≤ 3960) (hh : height.val ≤ 10)
    (hinv : ∀ j < height.val, nodeAt (ofArray out) (proof.val + 20 * (1 + j)) =
      node path.val[j]!) :
    sign.fors_sign_loop0_loop0 out path proof height ⦃ r =>
      r.val.take (proof.val + 20) = out.val.take (proof.val + 20) ∧
      ∀ j < 10, nodeAt (ofArray r) (proof.val + 20 * (1 + j)) = node path.val[j]! ⦄ := by
  unfold sign.fors_sign_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : Std.Array U8 3960#usize × Usize) => 10 - q.2.val)
    (inv := fun (q : Std.Array U8 3960#usize × Usize) => q.2.val ≤ 10 ∧
      q.1.val.take (proof.val + 20) = out.val.take (proof.val + 20) ∧
      ∀ j < q.2.val, nodeAt (ofArray q.1) (proof.val + 20 * (1 + j)) = node path.val[j]!)
  · rintro ⟨out', height⟩ ⟨hh, htake, hinv⟩
    simp only at hh htake hinv ⊢
    unfold sign.fors_sign_loop0_loop0.body
    simp only [global_simps]
    by_cases hlt : height < 10#usize
    · simp only [hlt, ↓reduceIte]
      have hlt' : height.val < 10 := by scalar_tac
      step*
      have hval : (index_mut_back s2).val = out'.val.setSlice! sibling.val a.val := by
        rw [s_post2, s2_post, s1_post, Std.Array.val_to_slice]
      have hsib : sibling.val = proof.val + 20 * (1 + height.val) := by scalar_tac
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [hval, take_setSlice_le _ _ _ _ (by scalar_tac) (by omega)]
        exact htake
      · intro j hj
        show nodeAt (ofList (index_mut_back s2).val) _ = _
        rw [hval]
        by_cases hje : j = height.val
        · subst hje
          have e := nodeAt_setSlice_inside out'.val a.val sibling.val 0 (by scalar_tac)
            (by scalar_tac)
          rw [Nat.add_zero] at e
          rw [← hsib, e, nodeAt_node, a_post, getElem!_pos path.val _ (by scalar_tac)]
        · rw [nodeAt_setSlice_before _ _ _ _ (by scalar_tac) (by omega)]
          exact hinv j (by omega)
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have he : height.val = 10 := by scalar_tac
      exact ⟨htake, fun j hj => hinv j (by omega)⟩
  · exact ⟨hh, rfl, hinv⟩

/-- Proof `t` of a FORS signature in the buffer `out`, for the opened leaves `lv`: the secret of
leaf `lv t` of tree `t` at offset `220 t`, then its ten siblings. -/
def ForsProofAt (k : Seeds) (p : Position) (lv : Nat → Nat) (out : List U8) (t : Nat) : Prop :=
  nodeAt (ofList out) (220 * t) = Id.run (forsSecret Hashes.blake2 k p (1024 * t + lv t)) ∧
  ∀ j < 10, nodeAt (ofList out) (220 * t + 20 * (1 + j)) =
    forsNodeOf k p j (1024 * t / 2 ^ j + sibIdx (lv t) j)

/-- The loop of `sign::fors_sign` over the trees, from a state that holds the first roots and
proofs: root `j` is the root of FORS tree `j`. -/
theorem fors_sign_loop_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (p : Position) (hk : PosRel key p)
    (leaves : Std.Array U32 18#usize) (hleaves : ∀ t < 18, leaves.val[t]!.val < 1024)
    (iter : core.ops.range.Range Usize) (out : Std.Array U8 3960#usize)
    (secret : Std.Array U8 20#usize) (roots : Std.Array (Std.Array U8 20#usize) 18#usize)
    (hend : iter.end = 18#usize) (hstart : iter.start.val ≤ 18)
    (hinv : ∀ j < iter.start.val, node roots.val[j]! = forsNodeOf k p 10 j)
    (hout : ∀ j < iter.start.val, ForsProofAt k p (fun t => leaves.val[t]!.val) out.val j) :
    sign.fors_sign_loop0 iter signer leaves out secret key roots ⦃ out' _ rts =>
      (∀ j < 18, node rts.val[j]! = forsNodeOf k p 10 j) ∧
      ∀ j < 18, ForsProofAt k p (fun t => leaves.val[t]!.val) out'.val j ⦄ := by
  unfold sign.fors_sign_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range Usize × Std.Array U8 3960#usize ×
      Std.Array U8 20#usize × Std.Array (Std.Array U8 20#usize) 18#usize) => 18 - q.1.start.val)
    (inv := fun (q : core.ops.range.Range Usize × Std.Array U8 3960#usize ×
      Std.Array U8 20#usize × Std.Array (Std.Array U8 20#usize) 18#usize) =>
      q.1.end = 18#usize ∧ q.1.start.val ≤ 18 ∧
      (∀ j < q.1.start.val, node q.2.2.2.val[j]! = forsNodeOf k p 10 j) ∧
      ∀ j < q.1.start.val, ForsProofAt k p (fun t => leaves.val[t]!.val) q.2.1.val j)
  · rintro ⟨it, out, secret, roots⟩ ⟨hend, hstart, hinv, hout⟩
    simp only at hend hstart hinv hout ⊢
    unfold sign.fors_sign_loop0.body
    simp only [global_simps]
    step
    by_cases hlt : it.start.val < it.end.val
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      have hlt' : it.start.val < 18 := by scalar_tac
      simp only
      step as ⟨first, hfirst⟩
      have hfirst' : first.val = 1024 * it.start.val := hfirst
      step as ⟨chosen, hchosen⟩
      have hch : chosen.val < 1024 := by
        have := hleaves it.start.val hlt'
        rw [getElem!_pos leaves.val _ (by scalar_tac)] at this
        rw [hchosen]
        exact this
      step with fors_tree_spec signer k hsk key p hk first chosen it.start.val hlt' hfirst'
        hch secret
      step as ⟨x, hx⟩
      step as ⟨i, hi⟩
      step as ⟨proof, hproof⟩
      have hproof' : proof.val = 220 * it.start.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step with fors_secret_spec signer k hsk key p hk i1 secret1 as ⟨secret2, hsecret2⟩
      step as ⟨i2, hi2⟩
      step
      step
      step
      have hval : (index_mut_back s2).val = out.val.setSlice! proof.val secret2.val := by
        rw [s_post2, s2_post, s1_post, Std.Array.val_to_slice]
      step with fors_path_loop_spec _ path proof 0#usize (by omega) (by simp)
        as ⟨out2, hout2take, hout2path⟩
      step as ⟨roots1, hroots1⟩
      have hl : it.start.val < roots.val.length := by scalar_tac
      have hkeep : ∀ off, off + 20 ≤ proof.val →
          nodeAt (ofList out2.val) off = nodeAt (ofList out.val) off := fun off hoff => by
        rw [nodeAt_of_take_eq _ _ _ off hout2take (by omega), hval,
          nodeAt_setSlice_before _ _ _ _ (by scalar_tac) hoff]
      refine ⟨by rw [o_post1, hend], by omega, ?_, ?_, by omega⟩
      · intro j hj
        rw [hroots1, Std.Array.set_val_eq]
        by_cases hje : j = it.start.val
        · subst hje
          rw [getElem!_set_self _ _ _ hl, tree_root_post]
        · rw [getElem!_set_ne _ _ _ _ (Ne.symm hje)]
          exact hinv j (by omega)
      · intro j hj
        by_cases hje : j = it.start.val
        · subst hje
          have hlv : (leaves.val[it.start.val]!).val = chosen.val := by
            rw [hchosen, getElem!_pos leaves.val _ (by scalar_tac)]
          refine ⟨?_, fun h hh => ?_⟩
          · have e := nodeAt_setSlice_inside out.val secret2.val proof.val 0 (by scalar_tac)
              (by scalar_tac)
            rw [Nat.add_zero] at e
            rw [← hproof', nodeAt_of_take_eq _ _ _ proof.val hout2take (by omega), hval, e,
              nodeAt_node, hsecret2, hi1, hfirst']
            simp only [hlv]
          · have e := hout2path h hh
            rw [← hproof', show nodeAt (ofList out2.val) _ = nodeAt (ofArray out2) _ from rfl, e,
              tree_root_post1 h hh, hfirst']
            simp only [hlv]
        · obtain ⟨h1, h2⟩ := hout j (by omega)
          refine ⟨?_, fun h hh => ?_⟩
          · rw [hkeep _ (by omega)]
            exact h1
          · rw [hkeep _ (by omega)]
            exact h2 h hh
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      simp only [WP.spec_ok]
      have h18 : it.start.val = 18 := by scalar_tac
      exact ⟨fun j hj => hinv j (by omega), fun j hj => hout j (by omega)⟩
  · exact ⟨hend, hstart, hinv, hout⟩

/-- The FORS public key of the specification is T of the eighteen tree roots. -/
theorem forsSign_fst_eq (k : Seeds) (p : Position) (indices : Vector Nat 18) :
    (forsSign Hashes.blake2 k p indices).run.1 =
      Id.run (forsPublicKey Hashes.blake2 k.S p
        (Vector.ofFn fun t : Fin 18 => forsNodeOf k p 10 t.val)) := by
  rw [forsSign_fst]
  have h : (Vector.ofFn fun t : Fin 18 => (forsTree Hashes.blake2 k p t indices[t]).run.1) =
      Vector.ofFn fun t : Fin 18 => forsNodeOf k p 10 t.val := by
    apply Vector.ext
    intro t ht
    rw [Vector.getElem_ofFn, Vector.getElem_ofFn, forsTree_run, subtree_fst]
    rfl
  rw [h]

/-- `sign::fors_sign` returns the public key of the FORS instance at the position of the digest,
whatever leaves the digest opens. -/
theorem fors_sign_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (digest : hash.MessageDigest) (hleaves : ∀ t < 18, digest.fors_leaves.val[t]!.val < 1024)
    (out : Std.Array U8 3960#usize) (secret : Std.Array U8 20#usize) (indices : Vector Nat 18) :
    sign.fors_sign signer digest out secret ⦃ pk out' _ =>
      node pk = (forsSign Hashes.blake2 k (position 0 (u32 digest.index)) indices).run.1 ∧
      ∀ t < 18, ForsProofAt k (position 0 (u32 digest.index))
        (fun t => digest.fors_leaves.val[t]!.val) out'.val t ⦄ := by
  unfold sign.fors_sign
  have hS := hsk.hashes
  simp only [global_simps]
  step as ⟨key, hkey⟩
  step with fors_sign_loop_spec signer k hsk key (position 0 (u32 digest.index)) hkey
    digest.fors_leaves hleaves { start := 0#usize, «end» := 18#usize } out secret _ rfl
    (by simp) (by simp) (by simp) as ⟨out1, secret1, roots1, hroots, hproofs⟩
  step with compress_roots_spec signer.hashes k.S hS key _ hkey roots1 as ⟨pk, hpk⟩
  refine ⟨?_, hproofs⟩
  rw [hpk, nodes_eq_ofFn roots1 _ hroots, forsSign_fst_eq]
  rfl

end Refinement
