import Refinement.SignWots

/-!
# Refinement of the signer's trees

`sign::tree` in `src/sign.rs` builds the tree of one hypertree layer: the one-time public keys of
the built leaves (`SigningKey::leaves`), every level above them (`merkle_levels`), and for a
regular key the derived right siblings above the built height (`SigningKey::derived_sibling`).
This file proves that the root it returns is `xmssRoot`, the root of the specification's tree.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open Surface.Spec Bonsai.SpecLemmas
open zpq_blake2_160

/-! ## Lists -/

/-- Reading the element that was appended. -/
theorem getElem!_append_self {α : Type} [Inhabited α] (l : List α) (a : α) :
    (l ++ [a])[l.length]! = a := by
  simp

/-- Reading before an appended element. -/
theorem getElem!_append_lt {α : Type} [Inhabited α] (l : List α) (a : α) (j : Nat)
    (h : j < l.length) : (l ++ [a])[j]! = l[j]! := by
  simp [List.getElem?_append_left h]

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

/-- A node inside a prefix that two buffers share is the same in both. -/
theorem nodeAt_of_take_eq (l l' : List U8) (n off : Nat) (h : l'.take n = l.take n)
    (hoff : off + 20 ≤ n) : nodeAt (ofList l') off = nodeAt (ofList l) off := by
  rw [← nodeAt_take l' n off hoff, h, nodeAt_take l n off hoff]

/-! ## Leaves -/

/-- The loop of `SigningKey::fill_leaves`, from a state that holds the first leaves: leaf `j` of
the chunk is the one-time public key at leaf `start + j` of the tree. -/
theorem fill_leaves_loop_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (p : Position) (hk : PosRel key p) (start : Usize)
    (chunk : Slice (Std.Array U8 20#usize)) (offset : Usize)
    (hmax : start.val + chunk.length ≤ Usize.max) (ho : offset.val ≤ chunk.length)
    (hinv : ∀ j < offset.val, node chunk.val[j]! =
      Id.run (xmssLeaf Hashes.blake2 k p (start.val + j))) :
    sign.SigningKey.fill_leaves_loop signer key start chunk offset ⦃ r =>
      r.length = chunk.length ∧ ∀ j < chunk.length, node r.val[j]! =
        Id.run (xmssLeaf Hashes.blake2 k p (start.val + j)) ⦄ := by
  unfold sign.SigningKey.fill_leaves_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Slice (Std.Array U8 20#usize) × Usize) => chunk.length - q.2.val)
    (inv := fun (q : Slice (Std.Array U8 20#usize) × Usize) =>
      q.1.length = chunk.length ∧ q.2.val ≤ chunk.length ∧
      ∀ j < q.2.val, node q.1.val[j]! = Id.run (xmssLeaf Hashes.blake2 k p (start.val + j)))
  · rintro ⟨chunk', offset⟩ ⟨hlen, ho, hinv⟩
    simp only at hlen ho hinv ⊢
    unfold sign.SigningKey.fill_leaves_loop.body
    simp only
    by_cases hlt : offset < chunk'.len
    · simp only [hlt, ↓reduceIte]
      have hlt' : offset.val < chunk'.length := by scalar_tac
      step
      step
      step with wots_public_key_spec signer k hsk { key with leaf := i2 }
        { p with leaf := (start.val + offset.val).toUInt32 }
        ⟨hk.layer, hk.tree, by rw [i2_post, u32_cast_usize, i1_post]⟩
      step*
      have hs : s.val = chunk'.val.set offset.val a := by rw [s_post, Slice.set_val_eq]
      have hsl : s.length = chunk'.length := by simp [Slice.length, hs]
      refine ⟨by rw [hsl, hlen], by scalar_tac, ?_, by scalar_tac⟩
      intro j hj
      rw [hs]
      by_cases hje : j = offset.val
      · subst hje
        rw [getElem!_set_self _ _ _ hlt', a_post]
        rfl
      · rw [getElem!_set_ne _ _ _ _ (Ne.symm hje)]
        exact hinv j (by scalar_tac)
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have he : offset.val = chunk.length := by scalar_tac
      refine ⟨hlen, ?_⟩
      intro j hj
      exact hinv j (by omega)
  · exact ⟨rfl, ho, hinv⟩

/-- `SigningKey::leaves` returns the one-time public keys of the first `2^height` leaves of
the tree. -/
@[step]
theorem leaves_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (p : Position) (hk : PosRel key p) (height workers : Usize)
    (hh : height.val ≤ 16) :
    sign.SigningKey.leaves signer key height workers ⦃ v =>
      v.length = 2 ^ height.val ∧ ∀ j < 2 ^ height.val, node v.val[j]! =
        Id.run (xmssLeaf Hashes.blake2 k p j) ⦄ := by
  unfold sign.SigningKey.leaves
  simp only
  have hbits : height.val < System.Platform.numBits := by
    have := System.Platform.numBits_eq
    omega
  step
  have hi : i.val = 2 ^ height.val := by
    have hp : 2 ^ height.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hh
    have hsz : 2 ^ height.val < Usize.size := by scalar_tac
    rw [i_post, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hsz]
  have hclone : (core.clone.CloneArray 20#usize core.clone.CloneU8).clone
      (Std.Array.repeat 20#usize 0#u8) = ok (Std.Array.repeat 20#usize 0#u8) := by
    obtain ⟨a', ha, hp⟩ := exists_ok_of_spec (core.array.CloneArray.clone_spec
      core.clone.CloneU8 (Std.Array.repeat 20#usize 0#u8) (fun x _ => rfl))
    rw [← hp] at ha
    exact ha
  step
  simp only [lift, alloc.vec.Vec.deref_mut, bind_ok]
  have hlen : leaves.slice.length = 2 ^ height.val := by rw [← hi, ← leaves_post1]; rfl
  step with fill_leaves_loop_spec signer k hsk key p hk 0#usize leaves.slice 0#usize
    (by scalar_tac) (by simp) (by simp)
  refine ⟨by rw [← hlen, ← v_post]; rfl, ?_⟩
  intro j hj
  have h := v_post1 j (by rw [hlen]; exact hj)
  rw [Nat.zero_add] at h
  exact h

/-! ## Levels -/

/-- The inner loop of `merkle_levels`, from a state that holds the first parents: parent `i` is H
at the address of height `height` and index `i`, of the nodes `2i` and `2i + 1` of the level
below. -/
theorem merkle_parents_loop_spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (U32 × U32) (Std.Array U8 22#usize))
    (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (address_at : T0) (addr : Nat → Nat → Address)
    (haddr : ∀ h i : U32,
      inst.call address_at (h, i) ⦃ a => ofArray a = (addr h.val i.val).encode ⦄)
    (height : U32) (below : alloc.vec.Vec (Std.Array U8 20#usize))
    (iter : core.ops.range.Range Usize) (parents : alloc.vec.Vec (Std.Array U8 20#usize))
    (hend : 2 * iter.end.val ≤ below.length) (hsmall : iter.end.val ≤ 2 ^ 16)
    (hstart : iter.start.val ≤ iter.end.val) (hlen : parents.length = iter.start.val)
    (hinv : ∀ i < iter.start.val, node parents.val[i]! =
      Id.run (Hashes.blake2.H S (addr height.val i) (node below.val[2 * i]!)
        (node below.val[2 * i + 1]!))) :
    sign.merkle_levels_loop0_loop0 inst iter hashes address_at height below parents ⦃ r =>
      r.length = iter.end.val ∧ ∀ i < iter.end.val, node r.val[i]! =
        Id.run (Hashes.blake2.H S (addr height.val i) (node below.val[2 * i]!)
          (node below.val[2 * i + 1]!)) ⦄ := by
  unfold sign.merkle_levels_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range Usize × alloc.vec.Vec (Std.Array U8 20#usize)) =>
      iter.end.val - q.1.start.val)
    (inv := fun (q : core.ops.range.Range Usize × alloc.vec.Vec (Std.Array U8 20#usize)) =>
      q.1.end = iter.end ∧ q.1.start.val ≤ iter.end.val ∧ q.2.length = q.1.start.val ∧
      ∀ i < q.1.start.val, node q.2.val[i]! =
        Id.run (Hashes.blake2.H S (addr height.val i) (node below.val[2 * i]!)
          (node below.val[2 * i + 1]!)))
  · rintro ⟨it, parents⟩ ⟨hend', hstart, hlen, hinv⟩
    simp only at hend' hstart hlen hinv ⊢
    unfold sign.merkle_levels_loop0_loop0.body
    step
    by_cases hlt : it.start.val < it.end.val
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      simp only
      step
      step with haddr height i
      step*
      have hi : i.val = it.start.val := by
        rw [i_post, UScalar.cast_val_eq]
        have : it.start.val < 2 ^ 32 := by scalar_tac
        simp only [UScalarTy.U32_numBits_eq]
        omega
      have hpl : parents.val.length = it.start.val := hlen
      have hbl : 2 * iter.end.val ≤ below.val.length := hend
      have hie : it.end.val = iter.end.val := by rw [hend']
      have hl1 : i1.val < below.val.length := by omega
      have hl2 : i2.val < below.val.length := by omega
      refine ⟨by simp_all, by omega, ?_, ?_, by omega⟩
      · show parents1.val.length = iter1.start.val
        rw [parents1_post, List.length_append, hpl, hst]
        rfl
      · intro j hj
        rw [parents1_post]
        by_cases hje : j = it.start.val
        · subst hje
          rw [← hpl, getElem!_append_self, a3_post, hi, a1_post, a2_post, hpl,
            getElem!_pos below.val _ (by omega), getElem!_pos below.val _ (by omega)]
          simp only [i1_post, i2_post]
        · rw [getElem!_append_lt _ _ _ (by omega)]
          exact hinv j (by omega)
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      simp only [WP.spec_ok]
      have hie : it.end.val = iter.end.val := by rw [hend']
      have he : it.start.val = iter.end.val := by omega
      exact ⟨by rw [hlen, he], fun i hi => hinv i (by omega)⟩
  · exact ⟨rfl, hstart, hlen, hinv⟩

/-- Level `j` of `levels` holds the `2^(n - j)` nodes at height `j` of the tree with the leaves
`leaf` and the parent hash `par`. -/
def LevelsOk (leaf : Nat → Node) (par : Nat → Nat → Node → Node → Node) (n : Nat)
    (levels : List (alloc.vec.Vec (Std.Array U8 20#usize))) : Prop :=
  ∀ j < levels.length, (levels[j]!).val.length = 2 ^ (n - j) ∧
    ∀ i < 2 ^ (n - j), node (levels[j]!).val[i]! = Roadmap.L3.node leaf par j i

/-- The outer loop of `merkle_levels`, from a state that holds the first levels of a tree with
`2^n` leaves: it returns all `n + 1` levels. -/
theorem merkle_levels_loop_spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (U32 × U32) (Std.Array U8 22#usize))
    (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (address_at : T0) (addr : Nat → Nat → Address)
    (haddr : ∀ h i : U32,
      inst.call address_at (h, i) ⦃ a => ofArray a = (addr h.val i.val).encode ⦄)
    (leaf : Nat → Node) (n : Nat) (hn : n ≤ 16)
    (levels : alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 20#usize))) (height : U32)
    (hh : height.val = levels.length) (hpos : 1 ≤ levels.length) (hle : levels.length ≤ n + 1)
    (hok : LevelsOk leaf (fun h i L R => Id.run (Hashes.blake2.H S (addr h i) L R)) n
      levels.val) :
    sign.merkle_levels_loop0 inst hashes address_at levels height ⦃ r =>
      r.length = n + 1 ∧
      LevelsOk leaf (fun h i L R => Id.run (Hashes.blake2.H S (addr h i) L R)) n r.val ⦄ := by
  unfold sign.merkle_levels_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 20#usize)) × U32) =>
      n + 1 - q.1.length)
    (inv := fun (q : alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 20#usize)) × U32) =>
      q.2.val = q.1.length ∧ 1 ≤ q.1.length ∧ q.1.length ≤ n + 1 ∧
      LevelsOk leaf (fun h i L R => Id.run (Hashes.blake2.H S (addr h i) L R)) n q.1.val)
  · rintro ⟨levels, height⟩ ⟨hh, hpos, hle, hok⟩
    simp only at hh hpos hle hok ⊢
    unfold sign.merkle_levels_loop0.body
    simp only
    step
    step
    have hL : levels.val.length = levels.length := rfl
    have hi1 : i1.val = levels.val.length - 1 := by rw [i1_post]; rfl
    have hbelow : below = levels.val[levels.val.length - 1]! := by
      rw [below_post, getElem!_pos levels.val _ (by omega)]
      simp only [hi1]
    obtain ⟨hblen, hbnodes⟩ := hok (levels.val.length - 1) (by omega)
    rw [← hbelow] at hblen hbnodes
    by_cases hone : below.len = 1#usize
    · simp only [hone, ↓reduceIte, WP.spec_ok]
      have h1 : below.val.length = 1 := by
        have : below.len.val = 1 := by rw [hone]; rfl
        simpa using this
      have hz : n - (levels.val.length - 1) = 0 := by
        rw [h1] at hblen
        exact (Nat.pow_eq_one.mp hblen.symm).resolve_left (by decide)
      exact ⟨by omega, hok⟩
    · simp only [hone, ↓reduceIte]
      have hne : below.val.length ≠ 1 := by
        intro h
        apply hone
        have : below.len.val = 1 := by simpa using h
        scalar_tac
      have hm : n - (levels.val.length - 1) = (n - levels.val.length) + 1 := by
        have : n - (levels.val.length - 1) ≠ 0 := by
          intro h0
          rw [h0] at hblen
          exact hne hblen
        omega
      have hp2 : 2 ^ (n - (levels.val.length - 1)) = 2 ^ (n - levels.val.length) * 2 := by
        rw [hm, Nat.pow_succ]
      rw [hp2] at hblen
      have hpow : 2 ^ (n - levels.val.length) ≤ 2 ^ 16 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      step
      step
      have hi6 : i6.val = 2 ^ (n - levels.val.length) := by
        rw [i6_post]
        have : below.len.val = below.val.length := by simp
        rw [this, hblen]
        omega
      step with merkle_parents_loop_spec inst hashes S hS address_at addr haddr height below
        { start := 0#usize, «end» := i6 }
        (alloc.vec.Vec.with_capacity (Std.Array U8 20#usize) i4)
        (by show 2 * i6.val ≤ below.val.length; omega) (by show i6.val ≤ 2 ^ 16; omega)
        (by simp) (by simp [alloc.vec.Vec.with_capacity]) (by simp)
      step*
      have hl1 : levels1.val.length = levels.val.length + 1 := by rw [levels1_post]; simp
      have hh' : height.val = levels.val.length := hh
      refine ⟨by show height1.val = levels1.val.length; omega,
        by show 1 ≤ levels1.val.length; omega,
        by show levels1.val.length ≤ n + 1; omega, ?_,
        by show n + 1 - levels1.val.length < n + 1 - levels.val.length; omega⟩
      intro j hj
      rw [levels1_post]
      by_cases hje : j = levels.val.length
      · subst hje
        rw [getElem!_append_self]
        refine ⟨by rw [← hi6]; exact parents1_post, ?_⟩
        intro i hi
        rw [parents1_post1 i (by omega), hbnodes (2 * i) (by omega),
          hbnodes (2 * i + 1) (by omega), hh']
        obtain ⟨m, hm'⟩ : ∃ m, levels.val.length = m + 1 := ⟨levels.val.length - 1, by omega⟩
        simp only [hm', Nat.add_sub_cancel]
        rfl
      · rw [getElem!_append_lt _ _ _ (by omega)]
        exact hok j (by omega)
  · exact ⟨hh, hpos, hle, hok⟩

/-- `merkle_levels` returns the `n + 1` levels of the tree over `2^n` leaves, with H at the
addresses `addr`, which the closure `address_at` computes. -/
theorem merkle_levels_spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (U32 × U32) (Std.Array U8 22#usize))
    (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (address_at : T0) (addr : Nat → Nat → Address)
    (haddr : ∀ h i : U32,
      inst.call address_at (h, i) ⦃ a => ofArray a = (addr h.val i.val).encode ⦄)
    (leaves : alloc.vec.Vec (Std.Array U8 20#usize)) (n : Nat) (hn : n ≤ 16)
    (hlen : leaves.length = 2 ^ n) :
    sign.merkle_levels inst hashes leaves address_at ⦃ r =>
      r.length = n + 1 ∧
      LevelsOk (fun i => node leaves.val[i]!)
        (fun h i L R => Id.run (Hashes.blake2.H S (addr h i) L R)) n r.val ⦄ := by
  unfold sign.merkle_levels alloc.vec.FromVecArray.from
  simp only [bind_ok]
  apply merkle_levels_loop_spec inst hashes S hS address_at addr haddr _ n hn _ 1#u32
  · rfl
  · show 1 ≤ 1
    omega
  · show 1 ≤ n + 1
    omega
  · intro j hj
    obtain rfl : j = 0 := by
      have : j < 1 := hj
      omega
    exact ⟨hlen, fun i _ => rfl⟩

/-! ## Derived siblings -/

/-- The Rust label of derived siblings is the specification's. -/
theorem pruned_node_label : ofSlice params.PRUNED_NODE_LABEL = siblingLabel := by
  simp only [global_simps]
  rfl

/-- `SigningKey::derived_sibling` is the derived right sibling of the specification. -/
@[step]
theorem derived_sibling_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (key : hash.Position) (p : Position) (hk : PosRel key p) (height : U32) :
    sign.SigningKey.derived_sibling signer key height ⦃ r =>
      node r = Id.run (derivedSibling Hashes.blake2 k.S k.skPrf p height.val) ⦄ := by
  unfold sign.SigningKey.derived_sibling primitive.keyed_blake2b_512
  step
  step
  step
  simp only [lift, bind_ok]
  apply WP.spec_mono (truncate_digest_spec (m := 64) _ _ (by decide))
  intro r hr
  have h1 : ofArray signer.sk_prf = k.skPrf.toArray := by rw [← hsk.skPrf]; rfl
  have h2 : ofArray signer.hashes.pk_seed = k.S.toArray := by rw [← hsk.hashes.pk_seed]; rfl
  rw [hr, h1, h2, s1_post]
  simp [derivedSibling, Hashes.sibling, Hashes.query, Call.point, Hashes.blake2, first20,
    ofSlices_cons, ofSlices_nil, pruned_node_label, s_post, address_post]

/-! ## The tree of a layer -/

/-- The leftmost node at height `h` of the tree of `p` for the seeds `k`, with the leaves built up
to height `built`: `L3P.spine` with the one-time public keys, H at type 2 and the derived
siblings. -/
def treeSpine (k : Seeds) (p : Position) (built h : Nat) : Node :=
  Bonsai.L3P.spine (fun i => Id.run (xmssLeaf Hashes.blake2 k p i))
    (fun h i L R => Id.run (treeParent Hashes.blake2 k.S p h i L R))
    (fun h => Id.run (derivedSibling Hashes.blake2 k.S k.skPrf p h)) built h

/-- The levels of a tree below height `h`: below the built height, level `j` holds the
`2^(built - j)` nodes of the full tree over the built leaves; from the built height, level `j`
holds the leftmost node and the derived sibling. -/
def LowerLevels (k : Seeds) (p : Position) (built h : Nat)
    (levels : List (alloc.vec.Vec (Std.Array U8 20#usize))) : Prop :=
  (∀ j < built, (levels[j]!).val.length = 2 ^ (built - j) ∧
    ∀ i < 2 ^ (built - j), node (levels[j]!).val[i]! =
      Roadmap.L3.node (fun i => Id.run (xmssLeaf Hashes.blake2 k p i))
        (fun h i L R => Id.run (treeParent Hashes.blake2 k.S p h i L R)) j i) ∧
  ∀ j, built ≤ j → j < h → ∃ a b, (levels[j]!).val = [a, b] ∧
    node a = treeSpine k p built j ∧
    node b = Id.run (derivedSibling Hashes.blake2 k.S k.skPrf p j)

/-- The loop of `sign::tree` over the heights above the built leaves, from a state whose top
level is the leftmost node at height `iter.start`: it ends with the leftmost node at height
`iter.end` as the top level, and it keeps the levels below. -/
theorem tree_loop_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (layer : Usize) (tree leaf : U32) (p : Position)
    (hk : PosRel { layer := layer, tree := tree, leaf := leaf } p) (built : Nat)
    (iter : core.ops.range.Range Usize)
    (levels : alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 20#usize)))
    (hfull : iter.end.val ≤ 16) (hb : built ≤ iter.start.val)
    (hs : iter.start.val ≤ iter.end.val) (hlen : levels.val.length = iter.start.val + 1)
    (htop : ∃ x, (levels.val[iter.start.val]!).val = [x] ∧
      node x = treeSpine k p built iter.start.val)
    (hlow : LowerLevels k p built iter.start.val levels.val) :
    sign.tree_loop iter signer.mode signer.sk_seed signer.sk_prf signer.public_key signer.hashes
      signer.top layer tree leaf levels ⦃ r =>
      r.val.length = iter.end.val + 1 ∧ (∃ x, (r.val[iter.end.val]!).val = [x] ∧
        node x = treeSpine k p built iter.end.val) ∧
      LowerLevels k p built iter.end.val r.val ⦄ := by
  unfold sign.tree_loop
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range Usize ×
      alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 20#usize))) => iter.end.val - q.1.start.val)
    (inv := fun (q : core.ops.range.Range Usize ×
      alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 20#usize))) =>
      q.1.end = iter.end ∧ built ≤ q.1.start.val ∧ q.1.start.val ≤ iter.end.val ∧
      q.2.val.length = q.1.start.val + 1 ∧ (∃ x, (q.2.val[q.1.start.val]!).val = [x] ∧
        node x = treeSpine k p built q.1.start.val) ∧
      LowerLevels k p built q.1.start.val q.2.val)
  · rintro ⟨it, levels⟩ ⟨hend, hb, hs, hlen, ⟨x, hx, hnode⟩, hlow⟩
    simp only at hend hb hs hlen hx hnode hlow ⊢
    unfold sign.tree_loop.body
    have hS := hsk.hashes
    step
    have hie : it.end.val = iter.end.val := by rw [hend]
    by_cases hlt : it.start.val < it.end.val
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      simp only
      step
      step with derived_sibling_spec signer k hsk { layer := layer, tree := tree, leaf := leaf }
        p hk i3
      have hi3 : i3.val = it.start.val := by
        rw [i3_post, UScalar.cast_val_eq]
        simp only [UScalarTy.U32_numBits_eq]
        omega
      have hll : levels.len.val = levels.val.length := by simp
      step
      have htopv : top.val = it.start.val := by omega
      step
      have hv1 : v1.val = [x] := by
        rw [v1_post, ← hx, getElem!_pos levels.val _ (by omega)]
        simp only [htopv]
      step
      step
      have hi5 : i5.val = it.start.val := by
        rw [i5_post, UScalar.cast_val_eq]
        simp only [UScalarTy.U32_numBits_eq]
        omega
      step
      step
      have hl1 : (index_mut_back v2).val = levels.val.set it.start.val v2 := by
        rw [index_mut_back_post, alloc.vec.Vec.set_val_eq, htopv]
      have hl1len : (index_mut_back v2).val.length = it.start.val + 1 := by
        rw [hl1, List.length_set, hlen]
      step
      have hv3 : v3.val = [x, sibling] := by
        rw [v3_post]
        simp only [hl1, htopv]
        rw [List.getElem_set_self, v2_post, hv1]
        rfl
      step*
      simp only [alloc.vec.FromVecArray.from, bind_ok]
      step
      have ha4 : a4 = x := by rw [a4_post]; simp [hv3]
      have ha5 : a5 = sibling := by rw [a5_post]; simp [hv3]
      have hkeep : ∀ j < it.start.val, levels2.val[j]! = levels.val[j]! := fun j hj => by
        rw [levels2_post, getElem!_append_lt _ _ _ (by omega), hl1,
          getElem!_set_ne _ _ _ _ (by omega)]
      refine ⟨by rw [o_post1, hend], by omega, by omega, ?_, ⟨parent, ?_, ?_⟩, ⟨?_, ?_⟩,
        by omega⟩
      · rw [levels2_post, List.length_append, hl1len, hst]
        rfl
      · rw [levels2_post, hst, ← hl1len, getElem!_append_self]
        rfl
      · rw [hst, treeSpine, Bonsai.L3P.spine_succ_of_le _ _ _ _ hb, parent_post, ha4, ha5, hnode,
          sibling_post, hi3, i6_post, hi5]
        rfl
      · intro j hj
        rw [hkeep j (by omega)]
        exact hlow.1 j hj
      · intro j hbj hj
        by_cases hje : j = it.start.val
        · subst hje
          refine ⟨x, sibling, ?_, hnode, by rw [sibling_post, hi3]⟩
          rw [levels2_post, getElem!_append_lt _ _ _ (by omega), hl1,
            getElem!_set_self _ _ _ (by omega), v2_post, hv1]
          rfl
        · rw [hkeep j (by omega)]
          exact hlow.2 j hbj (by omega)
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      simp only [WP.spec_ok]
      have he : it.start.val = iter.end.val := by omega
      rw [← he]
      exact ⟨hlen, ⟨x, hx, hnode⟩, hlow⟩
  · exact ⟨rfl, hb, hs, hlen, htop, hlow⟩

/-- `LIVE_HEIGHTS[layer]` is the live height of the layer. -/
@[step]
theorem live_heights_index_spec (layer : Usize) (h : layer.val < 3) :
    Array.index_usize params.LIVE_HEIGHTS layer ⦃ r => r.val = liveHeight ⟨layer.val, h⟩ ⦄ := by
  simp only [global_simps]
  rcases usize_cases3 layer h with rfl | rfl | rfl <;> step* <;> simp_all

/-- The closure that `sign::tree` passes to `merkle_levels` computes the addresses of tree
nodes. -/
theorem sign_tree_closure_spec {T0 : Type} (inst : trace.Laps T0) (key : hash.Position)
    (p : Position) (hk : PosRel key p) (h i : U32) :
    sign.tree.closure.Insts.CoreOpsFunctionFnPairU32U32ArrayU822.call inst key (h, i)
      ⦃ a => ofArray a = (p.treeNode h.val i.val).encode ⦄ := by
  unfold sign.tree.closure.Insts.CoreOpsFunctionFnPairU32U32ArrayU822.call
  step*

/-- A node of a tree depends only on the leaves below it. -/
theorem node_congr {α : Type} (leaf leaf' : Nat → α) (par : Nat → Nat → α → α → α) (h i : Nat)
    (hl : ∀ j, i * 2 ^ h ≤ j → j < (i + 1) * 2 ^ h → leaf j = leaf' j) :
    Roadmap.L3.node leaf par h i = Roadmap.L3.node leaf' par h i := by
  induction h generalizing i with
  | zero => exact hl i (by simp) (by simp)
  | succ h ih =>
    rw [Roadmap.L3.node_succ, Roadmap.L3.node_succ, ih (2 * i), ih (2 * i + 1)]
    · intro j h1 h2
      exact hl j (by rw [Nat.pow_succ]; nlinarith) (by rw [Nat.pow_succ]; nlinarith)
    · intro j h1 h2
      exact hl j (by rw [Nat.pow_succ]; nlinarith) (by rw [Nat.pow_succ]; nlinarith)

/-- The leftmost node at the full height is the root of the specification's tree. -/
theorem treeSpine_eq_xmssRoot (k : Seeds) (p : Position) :
    treeSpine k p (builtHeight k.mode p.layer) (height p.layer) =
      Id.run (xmssRoot Hashes.blake2 k p.layer p.tree) := by
  rw [xmssRoot_run, xmssTree_run, prunedSubtree_fst]
  rfl

/-- `sign::tree` returns the levels of the tree at `key`, of which the top one is the root of
the specification's tree, for every clock whose laps return. -/
theorem tree_spec {T0 : Type} (inst : trace.Laps T0) (hlap : ∀ s : T0, ∃ r, inst.lap s = ok r)
    (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k) (key : hash.Position)
    (h : key.layer.val < 3) (workers : Usize) (stopwatch : T0) :
    sign.tree inst signer key workers stopwatch ⦃ r =>
      r.1.1.val.length = height ⟨key.layer.val, h⟩ + 1 ∧
      (∃ x, (r.1.1.val[height ⟨key.layer.val, h⟩]!).val = [x] ∧
        node x = Id.run (xmssRoot Hashes.blake2 k ⟨key.layer.val, h⟩ (u32 key.tree))) ∧
      LowerLevels k (positionOf key h) (builtHeight k.mode ⟨key.layer.val, h⟩)
        (height ⟨key.layer.val, h⟩) r.1.1.val ⦄ := by
  have hk := posRel_positionOf key h
  have hS := hsk.hashes
  unfold sign.tree
  step
  -- The built height: the live height for a regular key and the full height for a custody key.
  apply WP.spec_bind (Pₘ := fun (r : sign.KeyMode × Usize) =>
    r.1 = signer.mode ∧ r.2.val = builtHeight k.mode ⟨key.layer.val, h⟩)
  · have hm := hsk.mode
    cases hmode : signer.mode with
    | Regular =>
      simp only
      step
      rw [live1_post, ← hm, hmode]
      rfl
    | Custody =>
      simp only [WP.spec_ok]
      rw [full_post, ← hm, hmode]
      exact ⟨trivial, rfl⟩
  rintro ⟨km, live⟩ ⟨hkm, hlv'⟩
  subst hkm
  have hlv : live.val = builtHeight k.mode ⟨key.layer.val, h⟩ := hlv'
  have hbf : builtHeight k.mode ⟨key.layer.val, h⟩ ≤ height ⟨key.layer.val, h⟩ :=
    Bonsai.builtHeight_le _ _
  have hf16 : height ⟨key.layer.val, h⟩ ≤ 16 := by
    generalize (⟨key.layer.val, h⟩ : Fin 3) = l
    fin_cases l <;> decide
  step with leaves_spec signer k hsk key (positionOf key h) hk live workers (by omega)
    as ⟨leaves, hleaves_len, hleaves⟩
  obtain ⟨⟨t1, sw1⟩, hl1⟩ := hlap stopwatch
  rw [hl1]
  simp only [bind_ok]
  step with merkle_levels_spec (sign.tree.closure.Insts.CoreOpsFunctionFnPairU32U32ArrayU822 inst)
    signer.hashes k.S hS key (fun ht i => (positionOf key h).treeNode ht i)
    (sign_tree_closure_spec inst key (positionOf key h) hk) leaves live.val (by omega)
    hleaves_len as ⟨levels, hlevels_len, hlevels⟩
  obtain ⟨⟨t2, sw2⟩, hl2⟩ := hlap sw1
  rw [hl2]
  simp only [bind_ok]
  -- The top level after `merkle_levels` is the leftmost node at the built height.
  have hll : levels.val.length = live.val + 1 := hlevels_len
  obtain ⟨htl, htn⟩ := hlevels live.val (by omega)
  rw [Nat.sub_self, Nat.pow_zero] at htl htn
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp htl
  have hxn : node x = treeSpine k (positionOf key h) (builtHeight k.mode ⟨key.layer.val, h⟩)
      live.val := by
    have h0 := htn 0 (by omega)
    rw [hx] at h0
    rw [treeSpine, Bonsai.L3P.spine_of_le _ _ _ _ (by omega)]
    refine Eq.trans h0 (node_congr _ _ _ _ _ fun j _ hj => ?_)
    exact hleaves j (by simpa using hj)
  step with tree_loop_spec signer k hsk key.layer key.tree key.leaf (positionOf key h) hk
    (builtHeight k.mode ⟨key.layer.val, h⟩) { start := live, «end» := full } levels
    (by show full.val ≤ 16; omega) (by show _ ≤ live.val; omega)
    (by show live.val ≤ full.val; omega) hll ⟨x, hx, hxn⟩ ⟨fun j hj => by
        rw [← hlv] at hj ⊢
        obtain ⟨hjl, hjn⟩ := hlevels j (by omega)
        refine ⟨hjl, fun i hi => ?_⟩
        rw [hjn i hi]
        refine node_congr _ _ _ _ _ fun m _ hm => hleaves m ?_
        have e : 2 ^ live.val = 2 ^ (live.val - j) * 2 ^ j := by
          rw [← Nat.pow_add]
          congr 1
          omega
        rw [e]
        calc m < (i + 1) * 2 ^ j := hm
          _ ≤ 2 ^ (live.val - j) * 2 ^ j := Nat.mul_le_mul_right _ (by omega),
      fun j hbj hj => by
        have hj' : j < live.val := hj
        omega⟩
    as ⟨levels1, hlevels1_len, x1, hx1, hx1n, hlow1⟩
  obtain ⟨⟨t3, sw3⟩, hl3⟩ := hlap sw2
  rw [hl3]
  simp only [bind_ok]
  apply (WP.spec_ok _).mpr
  refine ⟨by rw [hlevels1_len, full_post], ⟨x1, by rw [← full_post]; exact hx1, ?_⟩,
    by rw [← full_post]; exact hlow1⟩
  rw [hx1n, full_post]
  exact treeSpine_eq_xmssRoot k (positionOf key h)

end Refinement
