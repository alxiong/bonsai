import Refinement.Randomizer
import Bonsai.Positions
import Bonsai.Sizes

/-!
# The three layers of a signature

The loop of `sign::sign_found` in `src/sign.rs` writes one layer of the signature per iteration:
the one-time signature of the node below under the smallest qualifying counter (`wots_sign`),
then the authentication path of its one-time key (`write_path`), from the levels of a tree that
it rebuilds (`tree`) or, in the top layer, from the levels that the key holds. The root of that
tree is the node that the next layer signs.

This file proves that one iteration writes `XmssSig.read` of `xmssSign` at the offset of its
layer and returns the root that `xmssSign` returns, and that it panics when the counter search of
`xmssSign` is exhausted (`sign_found_layer`). The three iterations write the layers of
`signLayers`, the layers of `signDetail` (`sign_found_loop_spec`).

The loop is generic in the counter rule and in the clock. The lemmas are about the honest rule,
`wots::smallest_counter`, and the clock `Untimed`, with which `sign::sign_honest` calls it.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open Surface.Spec Bonsai.SpecLemmas
open zpq_blake2_160

/-! ## The paths of the specification -/

/-- The authentication path of the specification's tree, node by node, for a built leaf. -/
theorem xmssTree_path (k : Seeds) (p : Position)
    (hx : p.leaf.toNat < 2 ^ builtHeight k.mode p.layer) (j : Nat) (hj : j < height p.layer) :
    (xmssTree Hashes.blake2 k p).run.2[j] =
      pathNode k p (builtHeight k.mode p.layer) p.leaf.toNat j := by
  rw [pathNode]
  exact prunedSubtree_snd _ _ _ _ _ _ _ (Bonsai.builtHeight_le _ _) hx hj

/-- The sibling at height `j` of leaf `x` of FORS tree `t`, as an index across the eighteen
trees: the first node of the tree at that height, plus the index of the sibling in the tree. -/
theorem fors_sibling_index (t x j : Nat) (hj : j < 10) :
    (t * 2 ^ 10 + x % 2 ^ 10) / 2 ^ j ^^^ 1 = 1024 * t / 2 ^ j + sibIdx (x % 2 ^ 10) j := by
  have hdiv : (t * 2 ^ 10 + x % 2 ^ 10) / 2 ^ j = 2 * (2 ^ (9 - j) * t) + x % 2 ^ 10 / 2 ^ j ∧
      1024 * t / 2 ^ j = 2 * (2 ^ (9 - j) * t) := by
    obtain ⟨g, rfl⟩ : ∃ g : Fin 10, g.val = j := ⟨⟨j, hj⟩, rfl⟩
    fin_cases g <;> simp <;> omega
  rw [hdiv.1, hdiv.2, sibIdx]
  rcases Nat.mod_two_eq_zero_or_one (x % 2 ^ 10 / 2 ^ j) with h | h
  · obtain ⟨m, hm⟩ : ∃ m, x % 2 ^ 10 / 2 ^ j = 2 * m :=
      ⟨_, (Nat.div_add_mod _ 2).symm.trans (by rw [h, Nat.add_zero])⟩
    rw [hm, ← Nat.mul_add, Nat.xor_one_of_even (even_two_mul _),
      Nat.xor_one_of_even (even_two_mul _)]
    omega
  · obtain ⟨m, hm⟩ : ∃ m, x % 2 ^ 10 / 2 ^ j = 2 * m + 1 :=
      ⟨_, (Nat.div_add_mod _ 2).symm.trans (by rw [h])⟩
    rw [hm, ← Nat.add_assoc, ← Nat.mul_add, Nat.xor_one_of_odd (odd_two_mul_add_one _),
      Nat.xor_one_of_odd (odd_two_mul_add_one _)]
    omega

/-- The sibling path of a FORS tree of the specification, node by node. -/
theorem forsTree_path (k : Seeds) (p : Position) (t x j : Nat) (hx : x < 1024) (hj : j < 10) :
    (forsTree Hashes.blake2 k p t x).run.2[j] =
      forsNodeOf k p j (1024 * t / 2 ^ j + sibIdx x j) := by
  rw [forsNodeOf]
  have e := subtree_snd (forsLeafNode Hashes.blake2 k p) (forsParent Hashes.blake2 k.S p) x 10 t
    j hj
  rw [fors_sibling_index t x j hj, Nat.mod_eq_of_lt (by omega : x < 2 ^ 10)] at e
  exact e

/-! ## The counter rule, the top tree and the constants -/

/-- The position of a Rust key is the specification position it is related to. -/
theorem positionOf_eq (key : hash.Position) (p : Position) (hk : PosRel key p)
    (h : key.layer.val < 3) : positionOf key h = p := by
  obtain ⟨layer, tree, leaf⟩ := p
  obtain ⟨hl, ht, hf⟩ := hk
  simp only at hl ht hf
  simp only [positionOf, Position.mk.injEq]
  exact ⟨Fin.ext hl, ht, hf⟩

/-- The rule of an honest signer returns the counter and the digits of `otsCounter`. -/
theorem honest_counter_spec (seed : Std.Array U8 20#usize) (layer : Usize) (key : hash.Position)
    (signed : Std.Array U8 20#usize) (p : Position) (hk : PosRel key p) (c : UInt32)
    (ds : Vector Nat 53)
    (hc : (otsCounter Hashes.blake2 (node seed) p (node signed)).run = some (c, ds)) :
    sign.Honest.Insts.Zpq_blake2_160SignCounterRule.counter () seed layer key signed
      ⦃ counter digits => u32 counter = c ∧ ∀ j, (hj : j < 53) → digits.val[j]!.val = ds[j] ⦄ := by
  have h3 : key.layer.val < 3 := by rw [hk.layer]; exact p.layer.isLt
  have h := counter_refines seed key signed h3
  rw [positionOf_eq key p hk h3, hc] at h
  obtain ⟨counter, digits, heq, hcounter, hdigits⟩ := h
  unfold sign.Honest.Insts.Zpq_blake2_160SignCounterRule.counter
  rw [heq, WP.spec_ok]
  refine ⟨hcounter, fun j hj => ?_⟩
  have e : (digits.val.map (·.val))[j]! = ds.toList[j]! := by rw [hdigits]
  have hl : j < digits.val.length := by simp; exact hj
  simpa [hl, hj] using e

/-- The rule of an honest signer panics when `otsCounter` is exhausted. -/
theorem honest_counter_fail (seed : Std.Array U8 20#usize) (layer : Usize) (key : hash.Position)
    (signed : Std.Array U8 20#usize) (p : Position) (hk : PosRel key p)
    (hc : (otsCounter Hashes.blake2 (node seed) p (node signed)).run = none) :
    sign.Honest.Insts.Zpq_blake2_160SignCounterRule.counter () seed layer key signed =
      fail .assertionFailure := by
  have h3 : key.layer.val < 3 := by rw [hk.layer]; exact p.layer.isLt
  have h := counter_refines seed key signed h3
  rw [positionOf_eq key p hk h3, hc] at h
  exact h

/-- The key `signer` holds the levels of the top tree for the seeds `k`: seventeen levels, of
which the last is the root of tree 0 of layer 2, and the lower ones are the levels of
`sign::tree`. -/
def TopLevels (signer : sign.SigningKey) (k : Seeds) : Prop :=
  signer.top.val.length = 17 ∧
  (∃ x, (signer.top.val[16]!).val = [x] ∧ node x = Id.run (xmssRoot Hashes.blake2 k 2 0)) ∧
  LowerLevels k { layer := 2, tree := 0, leaf := 0 } (builtHeight k.mode 2) 16 signer.top.val

/-- `N` is 20. -/
theorem params_n : params.N = 20#usize := by simp [global_simps]

/-- `WOTS_BYTES` evaluates to 1,064 without overflow. -/
theorem wots_bytes : params.WOTS_BYTES = ok 1064#usize := by
  apply eq_ok_of_spec
  simp only [global_simps]
  step*

/-- `TOP_LAYER` evaluates to 2. -/
theorem top_layer : sign.TOP_LAYER = ok 2#usize := by
  apply eq_ok_of_spec
  simp only [global_simps]
  step*

/-- `FORS_BYTES` evaluates to 3,960 without overflow. -/
theorem fors_bytes : sign.FORS_BYTES = ok 3960#usize := by
  apply eq_ok_of_spec
  simp only [global_simps]
  step*

/-- `SIGNATURE_BYTES` evaluates to 7,812 without overflow. -/
theorem signature_bytes : params.SIGNATURE_BYTES = ok 7812#usize := by
  apply eq_ok_of_spec
  simp only [global_simps]
  step*

/-- The heights and the offsets of the layers fit the signature buffer. -/
theorem layer_bounds :
    ∀ l : Fin 3, height l ≤ 16 ∧ offsetOts l + 1064 + 20 * height l ≤ 7812 := by
  decide

/-! ## Buffers that share a prefix -/

/-- A field inside a prefix that two buffers share is the same in both. -/
theorem take_drop_of_take_eq {α : Type} (l l' : List α) (n off c : Nat)
    (h : l'.take n = l.take n) (hc : off + c ≤ n) :
    (l'.drop off).take c = (l.drop off).take c := by
  have e : ∀ m : List α, (m.drop off).take c = ((m.take n).drop off).take c := by
    intro m
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rw [e l', e l, h]

/-- Two buffers that share a prefix share every shorter prefix. -/
theorem take_of_take_eq {α : Type} (l l' : List α) (n m : Nat) (h : l'.take n = l.take n)
    (hm : m ≤ n) : l'.take m = l.take m := by
  have e := congrArg (List.take m) h
  rwa [List.take_take, List.take_take, Nat.min_eq_left hm] at e

/-- The levels of a tree depend on the layer and the tree of the position only. -/
theorem lowerLevels_congr (k : Seeds) (p p' : Position) (hl : p.layer = p'.layer)
    (ht : p.tree = p'.tree) (built h : Nat)
    (levels : List (alloc.vec.Vec (Std.Array U8 20#usize)))
    (hlow : LowerLevels k p built h levels) : LowerLevels k p' built h levels := by
  obtain ⟨layer, tree, leaf⟩ := p
  obtain ⟨layer', tree', leaf'⟩ := p'
  simp only at hl ht
  subst hl ht
  exact hlow

/-- The clock of the untraced signer always returns. -/
theorem untimed_lap (s : trace.Untimed) :
    ∃ r, trace.Untimed.Insts.Zpq_blake2_160TraceLaps.lap s = ok r := ⟨_, rfl⟩

/-! ## One iteration of the loop -/

/-- One iteration of the loop of `sign_found` at layer `l`, when the counter search of the layer
finds the counter `c` with the digits `ds`. It writes `be32 c`, the 53 chain values at their
digits and the authentication path of the one-time key at the offset of the layer, keeps the
bytes before that offset, and continues with the root of the tree of the layer as the node to
sign and with the number of that tree as the index. The top layer reads the levels that the key
holds, and the lower layers rebuild their tree. -/
theorem sign_found_body_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (htop : TopLevels signer k)
    (iter : core.ops.range.Range Usize) (l : Fin 3) (hstart : iter.start.val = l.val)
    (hend : iter.end = 3#usize)
    (a : Std.Array U64 3#usize) (a1 : Std.Array U32 3#usize) (a2 : Std.Array U64 3#usize)
    (a3 : Std.Array trace.TreeTrace 2#usize) (i : U64) (out : Std.Array U8 7812#usize)
    (signed : Std.Array U8 20#usize) (index : U32) (offset : Usize)
    (hoff : offset.val = offsetOts l)
    (hlive : (position l (u32 index)).leaf.toNat < 2 ^ builtHeight k.mode l)
    (htree : l.val = 2 → (position l (u32 index)).tree = 0)
    (c : UInt32) (ds : Vector Nat 53)
    (hc : (otsCounter Hashes.blake2 k.S (position l (u32 index)) (node signed)).run =
      some (c, ds)) :
    sign.sign_found_loop.body sign.Honest.Insts.Zpq_blake2_160SignCounterRule
      trace.Untimed.Insts.Zpq_blake2_160TraceLaps signer () iter () a a1 a2 a3 i out signed
      index offset ⦃ r => ∃ iter' a4 a5 a6 a7 i' out2 signed1 index1 offset2,
        r = cont (iter', (), a4, a5, a6, a7, i', out2, signed1, index1, offset2) ∧
        iter'.start.val = l.val + 1 ∧ iter'.end = 3#usize ∧
        offset2.val = offsetOts l + 1064 + 20 * height l ∧
        u32 index1 = (position l (u32 index)).tree ∧
        node signed1 = (xmssTree Hashes.blake2 k (position l (u32 index))).run.1 ∧
        out2.val.take offset.val = out.val.take offset.val ∧
        ofList ((out2.val.drop offset.val).take 4) = be32 c ∧
        (∀ j, (hj : j < 53) → nodeAt (ofArray out2) (offset.val + 4 + 20 * j) =
          Id.run (otsChainValue Hashes.blake2 k (position l (u32 index)) j ds[j])) ∧
        (∀ j, (hj : j < height l) → nodeAt (ofArray out2) (offset.val + 1064 + 20 * j) =
          (xmssTree Hashes.blake2 k (position l (u32 index))).run.2[j]) ⦄ := by
  have hnum := layer_bounds l
  unfold sign.sign_found_loop.body
  simp only [wots_bytes, top_layer, params_n, bind_ok]
  step
  have hlt : iter.start.val < iter.end.val := by rw [hstart, hend]; simp
  simp only [hlt, ↓reduceIte] at o_post
  obtain ⟨rfl, hst⟩ := o_post
  simp only
  step with Position.new_spec iter.start index (by omega) as ⟨key, hkey⟩
  have hl : (⟨iter.start.val, by omega⟩ : Fin 3) = l := Fin.ext hstart
  rw [hl] at hkey
  step with honest_counter_spec signer.hashes.pk_seed iter.start key signed _ hkey c ds
    (by rw [hsk.hashes.pk_seed]; exact hc) as ⟨counter, digits, hcounter, hdigits⟩
  simp only [trace.Untimed.Insts.Zpq_blake2_160TraceLaps.lap, bind_ok]
  simp only [lift, bind_ok]
  step as ⟨a4, ha4⟩
  step as ⟨a5, ha5⟩
  step as ⟨i4, hi4⟩
  step as ⟨s, index_mut_back, hs1, hs2⟩
  have hs1064 : s.len = 1064#usize := by scalar_tac
  simp only [core.array.TryFromMutArraySlice.try_from, hs1064, ↓reduceDIte, bind_ok,
    core.result.Result.unwrap.mut]
  step with wots_sign_spec signer k hsk key _ hkey counter digits _ as ⟨wots1, hw4, hwn⟩
  step as ⟨offset1, hoffset1⟩
  step as ⟨a6, ha6⟩
  step with heights_index_spec iter.start (by omega) as ⟨i6, hi6⟩
  rw [hl] at hi6
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  step as ⟨path, index_mut_back1, hp1, hp2⟩
  have hp : positionOf key (by rw [hkey.layer]; exact l.isLt) = position l (u32 index) :=
    positionOf_eq key _ hkey _
  have hleaf : (position l (u32 index)).leaf.toNat = key.leaf.val := by
    rw [← hkey.leaf]; rfl
  have hmid : (index_mut_back (if wots1.length = s.length then Slice.from wots1.val (by scalar_tac)
      else s)).val = out.val.setSlice! offset.val wots1.val := by
    rw [‹∀ s' : Slice U8, (index_mut_back s').val = _›]
    have : wots1.length = s.length := by scalar_tac
    simp [this]
  rw [hmid] at hp1
  have hback1 : ∀ s' : Slice U8, (index_mut_back1 s').val =
      (out.val.setSlice! offset.val wots1.val).setSlice! offset1.val s'.val := by
    intro s'
    rw [‹∀ s' : Slice U8, (index_mut_back1 s').val = _›, hmid]
  apply WP.spec_bind (Pₘ := fun (r : Unit × Std.Array trace.TreeTrace 2#usize ×
      Std.Array U8 20#usize × Slice U8) =>
    node r.2.2.1 = (xmssTree Hashes.blake2 k (position l (u32 index))).run.1 ∧
    r.2.2.2.length = 20 * height l ∧
    ∀ j < height l, nodeAt (ofSlice r.2.2.2) (20 * j) =
      pathNode k (position l (u32 index)) (builtHeight k.mode l) key.leaf.val j)
  · by_cases htl : iter.start = 2#usize
    · rw [ite_eq_left htl]
      obtain rfl : l = 2 := Fin.ext (by rw [← hstart, htl]; rfl)
      obtain ⟨hlen, ⟨x, hx, hxn⟩, hlow⟩ := htop
      have ht0 : (position 2 (u32 index)).tree = 0 := htree rfl
      have hlow' : LowerLevels k (position 2 (u32 index)) (builtHeight k.mode 2) 16
          signer.top.val :=
        lowerLevels_congr k { layer := 2, tree := 0, leaf := 0 } (position 2 (u32 index)) rfl
          ht0.symm _ _ _ hlow
      have hx' : key.leaf.val < 2 ^ builtHeight k.mode 2 := by rw [← hleaf]; exact hlive
      have h6 : i6.val = 16 := hi6
      have hpl' : path.length = 20 * 16 := by rw [hp2]; omega
      have h16 : (16 : Nat) ≤ 16 := Nat.le_refl _
      step with write_path_spec k (position 2 (u32 index)) (builtHeight k.mode 2) 16 signer.top
        key.leaf path x hlen h16 hx hlow' hx' hpl' as ⟨root, path1, hroot, hplen, hpath⟩
      refine ⟨?_, hplen, hpath⟩
      rw [hroot, hxn, xmssTree_fst, htree rfl]
      rfl
    · rw [ite_eq_right htl]
      have hl2 : iter.start.val < 2 := by scalar_tac
      have hkl : key.layer.val < 3 := by rw [hkey.layer]; exact l.isLt
      have hfl : (⟨key.layer.val, hkl⟩ : Fin 3) = l := Fin.ext hkey.layer
      obtain ⟨⟨⟨levels, tt⟩, sw⟩, heq, hlen, ⟨x, hx, hxn⟩, hlow⟩ := exists_ok_of_spec
        (tree_spec trace.Untimed.Insts.Zpq_blake2_160TraceLaps untimed_lap signer k hsk
          key hkl 1#usize ())
      rw [heq]
      simp only [bind_ok]
      rw [hfl] at hlen hx hxn hlow
      rw [hp] at hlow
      step as ⟨a8, ha8⟩
      have hx' : key.leaf.val < 2 ^ builtHeight k.mode l := by rw [← hleaf]; exact hlive
      have hpl' : path.length = 20 * height l := by rw [hp2]; omega
      step with write_path_spec k (position l (u32 index)) (builtHeight k.mode l) (height l)
        levels key.leaf path x hlen hnum.1 hx hlow hx' hpl' as ⟨root, path1, hroot, hplen, hpath⟩
      refine ⟨?_, hplen, hpath⟩
      rw [hroot, hxn, xmssTree_fst, hkey.tree]
      rfl
  rintro ⟨sw3, a7, signed1, path1⟩ ⟨hsigned, hplen, hpath⟩
  simp only at hsigned hplen hpath ⊢
  step as ⟨i10, hi10⟩
  step as ⟨offset2, hoffset2⟩
  step as ⟨i12, hi12⟩
  have hol : out.val.length = 7812 := by scalar_tac
  have hwl : wots1.val.length = 1064 := by scalar_tac
  have hml : (out.val.setSlice! offset.val wots1.val).length = 7812 := by
    rw [List.length_setSlice!, hol]
  have hpl : path1.val.length = 20 * height l := hplen
  refine ⟨iter1, a4, a5, a6, a7, i12, index_mut_back1 path1, signed1, key.tree, offset2, rfl,
    by omega, by rw [o_post1, hend], by scalar_tac, hkey.tree, hsigned, ?_, ?_, ?_, ?_⟩
  · rw [hback1, take_setSlice_le _ _ _ _ (by omega) (by omega),
      take_setSlice _ _ _ (by omega)]
  · have e1 : (index_mut_back1 path1).val.take offset1.val =
        (out.val.setSlice! offset.val wots1.val).take offset1.val := by
      rw [hback1, take_setSlice _ _ _ (by omega)]
    have e2 := drop_take_setSlice out.val wots1.val offset.val (by omega)
    rw [hwl] at e2
    have e3 := congrArg (List.take 4) e2
    rw [List.take_take, show min 4 1064 = 4 from rfl] at e3
    rw [take_drop_of_take_eq _ _ offset1.val offset.val 4 e1 (by omega), e3, hw4, hcounter]
  · intro j hj
    show nodeAt (ofList (index_mut_back1 path1).val) _ = _
    rw [hback1, nodeAt_setSlice_before _ _ _ _ (by omega) (by omega), Nat.add_assoc,
      nodeAt_setSlice_inside _ _ _ _ (by omega) (by omega), ← hdigits j hj]
    exact hwn j hj
  · intro j hj
    show nodeAt (ofList (index_mut_back1 path1).val) _ = _
    rw [hback1, ← hoffset1, nodeAt_setSlice_inside _ _ _ _ (by omega) (by omega),
      xmssTree_path k _ hlive j hj, hleaf]
    exact hpath j hj


/-- One iteration of the loop of `sign_found` panics when the counter search of its layer is
exhausted. -/
theorem sign_found_body_fail (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (iter : core.ops.range.Range Usize) (l : Fin 3) (hstart : iter.start.val = l.val)
    (hend : iter.end = 3#usize)
    (a : Std.Array U64 3#usize) (a1 : Std.Array U32 3#usize) (a2 : Std.Array U64 3#usize)
    (a3 : Std.Array trace.TreeTrace 2#usize) (i : U64) (out : Std.Array U8 7812#usize)
    (signed : Std.Array U8 20#usize) (index : U32) (offset : Usize)
    (hc : (otsCounter Hashes.blake2 k.S (position l (u32 index)) (node signed)).run = none) :
    sign.sign_found_loop.body sign.Honest.Insts.Zpq_blake2_160SignCounterRule
      trace.Untimed.Insts.Zpq_blake2_160TraceLaps signer () iter () a a1 a2 a3 i out signed
      index offset = fail .assertionFailure := by
  have hlt : iter.start.val < iter.end.val := by rw [hstart, hend]; simp
  obtain ⟨⟨o, iter1⟩, hn, ho, -, -⟩ := exists_ok_of_spec
    (core.iter.range.IteratorRange.next_Usize_some_spec iter hlt)
  subst ho
  obtain ⟨key, hk, hkey⟩ := exists_ok_of_spec (Position.new_spec iter.start index (by omega))
  have hl : (⟨iter.start.val, by omega⟩ : Fin 3) = l := Fin.ext hstart
  rw [hl] at hkey
  unfold sign.sign_found_loop.body
  have hf := honest_counter_fail signer.hashes.pk_seed iter.start key signed _ hkey
    (by rw [hsk.hashes.pk_seed]; exact hc)
  simp [hn, hk, hf]

/-- The iteration of the loop of `sign_found` after the last layer ends the loop. -/
theorem sign_found_body_done (signer : sign.SigningKey)
    (iter : core.ops.range.Range Usize) (hstart : iter.start.val = 3) (hend : iter.end = 3#usize)
    (a : Std.Array U64 3#usize) (a1 : Std.Array U32 3#usize) (a2 : Std.Array U64 3#usize)
    (a3 : Std.Array trace.TreeTrace 2#usize) (i : U64) (out : Std.Array U8 7812#usize)
    (signed : Std.Array U8 20#usize) (index : U32) (offset : Usize) :
    sign.sign_found_loop.body sign.Honest.Insts.Zpq_blake2_160SignCounterRule
      trace.Untimed.Insts.Zpq_blake2_160TraceLaps signer () iter () a a1 a2 a3 i out signed
      index offset = ok (done ((), a, a1, a2, a3, i, out, offset)) := by
  have hge : iter.start.val ≥ iter.end.val := by rw [hstart, hend]; simp
  obtain ⟨⟨o, iter1⟩, hn, ho, -⟩ := exists_ok_of_spec
    (core.iter.range.IteratorRange.next_Usize_none_spec iter hge)
  subst ho
  unfold sign.sign_found_loop.body
  simp [hn]

/-- The loop of `sign_found` runs one iteration, then continues or ends. -/
theorem sign_found_loop_unfold (signer : sign.SigningKey)
    (iter : core.ops.range.Range Usize)
    (a : Std.Array U64 3#usize) (a1 : Std.Array U32 3#usize) (a2 : Std.Array U64 3#usize)
    (a3 : Std.Array trace.TreeTrace 2#usize) (i : U64) (out : Std.Array U8 7812#usize)
    (signed : Std.Array U8 20#usize) (index : U32) (offset : Usize) :
    sign.sign_found_loop sign.Honest.Insts.Zpq_blake2_160SignCounterRule
      trace.Untimed.Insts.Zpq_blake2_160TraceLaps iter signer () () a a1 a2 a3 i out signed
      index offset = (do
        let r ← sign.sign_found_loop.body sign.Honest.Insts.Zpq_blake2_160SignCounterRule
          trace.Untimed.Insts.Zpq_blake2_160TraceLaps signer () iter () a a1 a2 a3 i out signed
          index offset
        match r with
        | cont (iter1, sw, a4, a5, a6, a7, i1, out1, signed1, index1, offset1) =>
          sign.sign_found_loop sign.Honest.Insts.Zpq_blake2_160SignCounterRule
            trace.Untimed.Insts.Zpq_blake2_160TraceLaps iter1 signer () sw a4 a5 a6 a7 i1 out1
            signed1 index1 offset1
        | done x => ok x) := by
  unfold sign.sign_found_loop
  rw [loop]
  congr 1
  funext r
  cases r <;> rfl


/-! ## One layer -/

/-- `xmssSign` is exhausted exactly when `otsCounter` is. -/
theorem xmssSign_eq_none (k : Seeds) (p : Position) (V : Node) :
    (xmssSign Hashes.blake2 k p V).run = none ↔
      (otsCounter Hashes.blake2 k.S p V).run = none := by
  rw [← otsSign_eq_none]
  unfold xmssSign
  rw [Id.run_bind]
  cases hc : (otsSign Hashes.blake2 k p V).run with
  | none => simp
  | some r =>
    obtain ⟨c, values⟩ := r
    simp

/-- A word inside a prefix that two buffers share is the same in both. -/
theorem be32At_of_take_eq (l l' : List U8) (n off : Nat) (h : l'.take n = l.take n)
    (hoff : off + 4 ≤ n) : be32At (ofList l') off = be32At (ofList l) off := by
  unfold be32At
  congr 1
  apply bits_congr
  intro i h1 h2
  have hi : i < n := by omega
  have e : ∀ m : List U8, m[i]? = (m.take n)[i]? := fun m => by
    rw [List.getElem?_take_of_lt hi]
  rw [getD_ofList, getD_ofList, e l', e l, h]

/-- The word at an offset whose four bytes are `be32 c` is `c`. -/
theorem be32At_of_bytes (l : List U8) (off : Nat) (c : UInt32)
    (h : ofList ((l.drop off).take 4) = be32 c) : be32At (ofList l) off = c := by
  have e1 := be32At_drop l off 0
  rw [Nat.add_zero] at e1
  have e2 := be32At_of_take_eq (l.drop off) ((l.drop off).take 4) 4 0
    (by rw [List.take_take, Nat.min_self]) (by omega)
  rw [← e1, ← e2, h]
  exact be32At_of_readsAt (readsAt_self _)

/-- A layer inside a prefix that two buffers share is the same in both. -/
theorem xmssSig_read_of_take_eq (l l' : List U8) (n : Nat) (layer : Fin 3)
    (h : l'.take n = l.take n) (hn : offsetOts layer + 1064 + 20 * height layer ≤ n) :
    XmssSig.read (ofList l') layer = XmssSig.read (ofList l) layer := by
  simp only [XmssSig.read, XmssSig.mk.injEq]
  refine ⟨be32At_of_take_eq l l' n _ h (by omega), ?_, ?_⟩
  · apply Vector.ext
    intro j hj
    rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
    have hj' : j < 53 := hj
    exact nodeAt_of_take_eq l l' n _ h (by simp only [counterBytes, nodeBytes]; omega)
  · apply Vector.ext
    intro j hj
    rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
    refine nodeAt_of_take_eq l l' n _ h ?_
    rw [Bonsai.Sizes.offsetPath_eq]
    simp only [Bonsai.Sizes.otsBytes_val, nodeBytes]
    omega

/-- A layer read from a buffer, from its fields at their offsets. -/
theorem xmssSig_read_eq (data : Bytes) (l : Fin 3) (sig : XmssSig (height l))
    (hc : be32At data (offsetOts l) = sig.counter)
    (hch : ∀ j, (hj : j < 53) → nodeAt data (offsetOts l + 4 + 20 * j) = sig.chains[j])
    (hp : ∀ j, (hj : j < height l) → nodeAt data (offsetOts l + 1064 + 20 * j) = sig.path[j]) :
    XmssSig.read data l = sig := by
  obtain ⟨c, chains, path⟩ := sig
  simp only [XmssSig.read, XmssSig.mk.injEq]
  refine ⟨hc, ?_, ?_⟩
  · apply Vector.ext
    intro j hj
    rw [Vector.getElem_ofFn]
    exact hch j hj
  · apply Vector.ext
    intro j hj
    rw [Vector.getElem_ofFn, Bonsai.Sizes.offsetPath_eq]
    exact hp j hj

/-- One iteration of the loop of `sign_found` writes the layer of `xmssSign` at its offset and
returns the root of its tree, or panics when `xmssSign` is exhausted. -/
theorem sign_found_layer (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (htop : TopLevels signer k)
    (iter : core.ops.range.Range Usize) (l : Fin 3) (hstart : iter.start.val = l.val)
    (hend : iter.end = 3#usize)
    (a : Std.Array U64 3#usize) (a1 : Std.Array U32 3#usize) (a2 : Std.Array U64 3#usize)
    (a3 : Std.Array trace.TreeTrace 2#usize) (i : U64) (out : Std.Array U8 7812#usize)
    (signed : Std.Array U8 20#usize) (index : U32) (offset : Usize)
    (hoff : offset.val = offsetOts l)
    (hlive : (position l (u32 index)).leaf.toNat < 2 ^ builtHeight k.mode l)
    (htree : l.val = 2 → (position l (u32 index)).tree = 0) :
    match (xmssSign Hashes.blake2 k (position l (u32 index)) (node signed)).run with
    | none =>
      sign.sign_found_loop.body sign.Honest.Insts.Zpq_blake2_160SignCounterRule
        trace.Untimed.Insts.Zpq_blake2_160TraceLaps signer () iter () a a1 a2 a3 i out signed
        index offset = fail .assertionFailure
    | some (sig, root) =>
      ∃ iter' a4 a5 a6 a7 i' out2 signed1 index1 offset2,
        sign.sign_found_loop.body sign.Honest.Insts.Zpq_blake2_160SignCounterRule
          trace.Untimed.Insts.Zpq_blake2_160TraceLaps signer () iter () a a1 a2 a3 i out signed
          index offset = ok (cont (iter', (), a4, a5, a6, a7, i', out2, signed1, index1, offset2)) ∧
        iter'.start.val = l.val + 1 ∧ iter'.end = 3#usize ∧
        offset2.val = offsetOts l + 1064 + 20 * height l ∧
        u32 index1 = (position l (u32 index)).tree ∧
        node signed1 = root ∧
        out2.val.take offset.val = out.val.take offset.val ∧
        XmssSig.read (ofArray out2) l = sig := by
  cases hc : (otsCounter Hashes.blake2 k.S (position l (u32 index)) (node signed)).run with
  | none =>
    rw [(xmssSign_eq_none _ _ _).mpr hc]
    exact sign_found_body_fail signer k hsk iter l hstart hend a a1 a2 a3 i out signed index
      offset hc
  | some x =>
    obtain ⟨c, ds⟩ := x
    have hx : (xmssSign Hashes.blake2 k (position l (u32 index)) (node signed)).run =
        some ({ counter := c
                chains := Vector.ofFn fun i : Fin 53 =>
                  (otsChainValue Hashes.blake2 k (position l (u32 index)) i ds[i]).run
                path := (xmssTree Hashes.blake2 k (position l (u32 index))).run.2 },
          (xmssTree Hashes.blake2 k (position l (u32 index))).run.1) :=
      (xmssSign_eq_some _ _ _ _ _ _).mpr
        ⟨(otsSign_eq_some _ _ _ _ _ _).mpr ⟨ds, hc, rfl⟩, rfl, rfl⟩
    rw [hx]
    obtain ⟨r, heq, iter', a4, a5, a6, a7, i', out2, signed1, index1, offset2, rfl, hs, he, ho,
      hidx, hV, htake, hcounter, hchains, hpath⟩ := exists_ok_of_spec
      (sign_found_body_spec signer k hsk htop iter l hstart hend a a1 a2 a3 i out signed index
        offset hoff hlive htree c ds hc)
    refine ⟨iter', a4, a5, a6, a7, i', out2, signed1, index1, offset2, heq, hs, he, ho, hidx,
      hV, htake, ?_⟩
    refine xmssSig_read_eq _ l _ ?_ ?_ ?_
    · rw [← hoff]
      exact be32At_of_bytes _ _ _ hcounter
    · intro j hj
      rw [← hoff]
      show _ = (Vector.ofFn fun i : Fin 53 =>
        (otsChainValue Hashes.blake2 k (position l (u32 index)) i ds[i]).run)[j]
      rw [Vector.getElem_ofFn]
      exact hchains j hj
    · intro j hj
      rw [← hoff]
      exact hpath j hj

/-! ## The three layers -/

/-- The three layers of a signature at the position `J`, from the node `V0` that the one-time
key of layer 0 signs: each layer signs the root of the tree below. `none` if a one-time counter
search is exhausted. -/
def signLayers (k : Seeds) (J : UInt32) (V0 : Node) :
    Option (XmssSig (height 0) × XmssSig (height 1) × XmssSig (height 2)) :=
  match (xmssSign Hashes.blake2 k (position 0 J) V0).run with
  | none => none
  | some (layer0, V1) =>
    match (xmssSign Hashes.blake2 k (position 1 (position 0 J).tree) V1).run with
    | none => none
    | some (layer1, V2) =>
      match (xmssSign Hashes.blake2 k (position 2 (position 1 (position 0 J).tree).tree)
        V2).run with
      | none => none
      | some (layer2, _) => some (layer0, layer1, layer2)

/-- The loop of `sign_found` writes the three layers of `signLayers` at their offsets and keeps
the bytes before them, or panics when a one-time counter search is exhausted. -/
theorem sign_found_loop_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (htop : TopLevels signer k) (J : UInt32) (hacc : acceptsPosition k.mode J = true)
    (a : Std.Array U64 3#usize) (a1 : Std.Array U32 3#usize) (a2 : Std.Array U64 3#usize)
    (a3 : Std.Array trace.TreeTrace 2#usize) (i : U64) (out : Std.Array U8 7812#usize)
    (signed : Std.Array U8 20#usize) (index : U32) (hindex : u32 index = J) :
    match signLayers k J (node signed) with
    | none =>
      sign.sign_found_loop sign.Honest.Insts.Zpq_blake2_160SignCounterRule
        trace.Untimed.Insts.Zpq_blake2_160TraceLaps { start := 0#usize, «end» := 3#usize }
        signer () () a a1 a2 a3 i out signed index 3980#usize = fail .assertionFailure
    | some (l0, l1, l2) =>
      ∃ a4 a5 a6 a7 i' out' offset',
        sign.sign_found_loop sign.Honest.Insts.Zpq_blake2_160SignCounterRule
          trace.Untimed.Insts.Zpq_blake2_160TraceLaps { start := 0#usize, «end» := 3#usize }
          signer () () a a1 a2 a3 i out signed index 3980#usize =
          ok ((), a4, a5, a6, a7, i', out', offset') ∧
        offset'.val = 7812 ∧ out'.val.take 3980 = out.val.take 3980 ∧
        XmssSig.read (ofArray out') 0 = l0 ∧ XmssSig.read (ofArray out') 1 = l1 ∧
        XmssSig.read (ofArray out') 2 = l2 := by
  subst hindex
  have hlive := Bonsai.acceptsPosition_leaf_lt k.mode (u32 index) hacc
  unfold signLayers
  rw [sign_found_loop_unfold]
  have h0 := sign_found_layer signer k hsk htop { start := 0#usize, «end» := 3#usize } 0 rfl rfl
    a a1 a2 a3 i out signed index 3980#usize rfl (hlive 0) (fun h => by cases h)
  cases hx0 : (xmssSign Hashes.blake2 k (position 0 (u32 index)) (node signed)).run with
  | none =>
    rw [hx0] at h0
    simp only at h0 ⊢
    simp [h0]
  | some x =>
    obtain ⟨sig0, V1⟩ := x
    rw [hx0] at h0
    obtain ⟨it1, b, b1, b2, b3, j1, out1, signed1, index1, offset1, heq1, hs1, he1, ho1, hidx1,
      hV1, htake1, hread1⟩ := h0
    rw [heq1]
    simp only [bind_ok]
    rw [sign_found_loop_unfold]
    have h1 := sign_found_layer signer k hsk htop it1 1 hs1 he1 b b1 b2 b3 j1 out1 signed1 index1
      offset1 ho1 (by rw [hidx1]; exact hlive 1) (fun h => by cases h)
    rw [hidx1, hV1] at h1
    cases hx1 : (xmssSign Hashes.blake2 k (position 1 (position 0 (u32 index)).tree) V1).run with
    | none =>
      rw [hx1] at h1
      simp only at h1 ⊢
      simp [h1]
    | some x =>
      obtain ⟨sig1, V2⟩ := x
      rw [hx1] at h1
      obtain ⟨it2, c, c1, c2, c3, j2, out2, signed2, index2, offset2, heq2, hs2, he2, ho2, hidx2,
        hV2, htake2, hread2⟩ := h1
      rw [heq2]
      simp only [bind_ok]
      rw [sign_found_loop_unfold]
      have h2 := sign_found_layer signer k hsk htop it2 2 hs2 he2 c c1 c2 c3 j2 out2 signed2
        index2 offset2 ho2 (by rw [hidx2]; exact hlive 2)
        (fun _ => by rw [hidx2]; exact Bonsai.pathPos_two_tree (u32 index))
      rw [hidx2, hV2] at h2
      cases hx2 : (xmssSign Hashes.blake2 k
          (position 2 (position 1 (position 0 (u32 index)).tree).tree) V2).run with
      | none =>
        rw [hx2] at h2
        simp only at h2 ⊢
        simp [h2]
      | some x =>
        obtain ⟨sig2, V3⟩ := x
        rw [hx2] at h2
        obtain ⟨it3, d, d1, d2, d3, j3, out3, signed3, index3, offset3, heq3, hs3, he3, ho3,
          hidx3, hV3, htake3, hread3⟩ := h2
        rw [heq3]
        simp only [bind_ok]
        rw [sign_found_loop_unfold, sign_found_body_done signer it3 hs3 he3]
        simp only [bind_ok]
        have e1 : offset1.val = 5204 := ho1
        have e2 : offset2.val = 6428 := ho2
        have e3 : offset3.val = 7812 := ho3
        rw [e1] at htake2
        rw [e2] at htake3
        have t1 : out1.val.take 3980 = out.val.take 3980 := htake1
        have t32 : out3.val.take 5204 = out2.val.take 5204 :=
          take_of_take_eq _ _ 6428 5204 htake3 (by decide)
        have t31 : out3.val.take 5204 = out1.val.take 5204 := t32.trans htake2
        refine ⟨d, d1, d2, d3, j3, out3, offset3, rfl, e3, ?_, ?_, ?_, hread3⟩
        · exact (take_of_take_eq _ _ 5204 3980 t31 (by decide)).trans t1
        · rw [← hread1]
          exact xmssSig_read_of_take_eq _ _ 5204 0 t31 (by decide)
        · rw [← hread2]
          exact xmssSig_read_of_take_eq _ _ 6428 1 htake3 (by decide)

end Refinement
