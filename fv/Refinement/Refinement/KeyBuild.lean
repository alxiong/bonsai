import Refinement.Sign

/-!
# The key that `SigningKey::build` assembles

Plan: `fv/plans/rust-refinement.md`, RB-SIGN step 3.

`SigningKey::build` in `src/sign.rs` derives SK.seed and SK.prf (`derive_secrets`), then calls
two functions that Aeneas translates: `with_seeds`, which makes a key that holds the seeds, the
hashes of the public seed and no top tree, and `prepare_top`, which builds the top tree with
`sign::tree`, keeps its levels and writes its root to the public key.

`key_build_refines` proves the statement `KeyBuildRefines` of `Refinement/SignerStatement.lean`:
the key that the two functions return satisfies `KeyBuilt`, the premise of `SignRefines`, and it
is the key of the specification's `keyGen` whenever the seeds are those of `deriveSeeds`.

`KeyBuilt` names a run of `sign::tree` on the finished key without its levels. `prepare_top` runs
`sign::tree` before it writes the root to the public key. Both runs return the same levels,
because the levels of a tree are determined by its nodes (`levels_unique`).
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open Surface.Spec Bonsai.SpecLemmas
open zpq_blake2_160

/-! ## The levels of a tree -/

/-- The levels of a tree are determined by its nodes: two lists of levels with the same root
and the same lower levels are equal. -/
theorem levels_unique (k : Seeds) (p : Position) (built h : Nat) (hb : built ≤ h)
    (l1 l2 : List (alloc.vec.Vec (Std.Array U8 20#usize)))
    (hlen1 : l1.length = h + 1) (hlen2 : l2.length = h + 1)
    (x1 x2 : Std.Array U8 20#usize) (ht1 : (l1[h]!).val = [x1]) (ht2 : (l2[h]!).val = [x2])
    (hx : node x1 = node x2)
    (hl1 : LowerLevels k p built h l1) (hl2 : LowerLevels k p built h l2) : l1 = l2 := by
  apply List.ext_getElem (by omega)
  intro j hj1 hj2
  have e1 : l1[j] = l1[j]! := (getElem!_pos l1 j hj1).symm
  have e2 : l2[j] = l2[j]! := (getElem!_pos l2 j hj2).symm
  rw [e1, e2]
  apply alloc.vec.Vec.ext
  by_cases hjb : j < built
  · obtain ⟨hn1, hv1⟩ := hl1.1 j hjb
    obtain ⟨hn2, hv2⟩ := hl2.1 j hjb
    apply List.ext_getElem (by rw [hn1, hn2])
    intro i hi1 hi2
    have hi : i < 2 ^ (built - j) := by rw [← hn1]; exact hi1
    apply node_injective
    have a1 := hv1 i hi
    have a2 := hv2 i hi
    rw [getElem!_pos _ i hi1] at a1
    rw [getElem!_pos _ i hi2] at a2
    rw [a1, a2]
  · by_cases hjh : j < h
    · obtain ⟨a, b, hab, ha, hbb⟩ := hl1.2 j (by omega) hjh
      obtain ⟨a', b', hab', ha', hbb'⟩ := hl2.2 j (by omega) hjh
      rw [hab, hab', node_injective (ha.trans ha'.symm), node_injective (hbb.trans hbb'.symm)]
    · obtain rfl : j = h := by omega
      rw [ht1, ht2, node_injective hx]

/-! ## `with_seeds` and `prepare_top` -/

/-- `boxed` copies a secret. -/
theorem boxed_spec (secret : Std.Array U8 20#usize) : sign.boxed secret ⦃ r => r = secret ⦄ := by
  unfold sign.boxed
  step*
  rw [Std.Array.eq_iff, to_slice_mut_back_post, s2_post, s1_post,
    Std.Array.from_slice_val _ _ (by simp)]
  simp

/-- `Hashes::new` keeps the public seed. -/
theorem hashes_new_pk_seed (pk_seed : Std.Array U8 20#usize) (h : hash.Hashes)
    (hn : hash.Hashes.new pk_seed = ok h) : h.pk_seed = pk_seed := by
  have hs := Refinement.Hashes.new_spec pk_seed
  rw [hn, WP.spec_ok] at hs
  exact node_injective hs.pk_seed

/-- `with_seeds` returns a key with the mode and the two seeds it is given, the hashes of the
public seed, and a public key that starts with the public seed. -/
theorem with_seeds_spec (mode : sign.KeyMode) (seed prf pk_seed : Std.Array U8 20#usize) :
    sign.with_seeds mode seed prf pk_seed ⦃ key =>
      key.mode = mode ∧ key.sk_seed = seed ∧ key.sk_prf = prf ∧
      hash.Hashes.new pk_seed = ok key.hashes ∧
      nodeAt (ofArray key.public_key) 0 = node pk_seed ⦄ := by
  unfold sign.with_seeds
  simp only [params_n, lift, bind_ok]
  step as ⟨s, index_mut_back, hs1, hs2, hs3⟩
  step as ⟨s2, hs2v⟩
  obtain ⟨h, hn, -⟩ := exists_ok_of_spec (Refinement.Hashes.new_spec pk_seed)
  rw [hn]
  simp only [bind_ok]
  step with boxed_spec as ⟨a, ha⟩
  step with boxed_spec as ⟨a1, ha1⟩
  refine ⟨ha, ha1, ?_⟩
  show nodeAt (ofList (index_mut_back s2).val) 0 = _
  have e := nodeAt_setSlice_inside (Std.Array.repeat 40#usize 0#u8).val pk_seed.val 0 0
    (by simp) (by simp)
  rw [hs3, hs2v, Std.Array.val_to_slice, e, nodeAt_node]

/-- `root` reads the node of the top level. -/
theorem root_spec (levels : alloc.vec.Vec (alloc.vec.Vec (Std.Array U8 20#usize))) (n : Nat)
    (x : Std.Array U8 20#usize) (hlen : levels.val.length = n + 1)
    (htop : (levels.val[n]!).val = [x]) : sign.root levels ⦃ r => r = x ⦄ := by
  unfold sign.root
  have hll : levels.len.val = n + 1 := by simp [hlen]
  step as ⟨i1, hi1⟩
  step as ⟨v, hv⟩
  have hv' : v.val = [x] := by
    rw [hv, ← htop, getElem!_pos levels.val _ (by omega)]
    congr 2
    omega
  have hvl : v.val.length = 1 := by rw [hv']; rfl
  step as ⟨a, ha⟩
  rw [ha]
  simp [hv']

/-- The position of the top tree. -/
theorem position_top : position 2 (u32 0#u32) = { layer := 2, tree := 0, leaf := 0 } := by
  decide

/-- `prepare_top` keeps the mode, the seeds and the hashes of the key. It stores the levels of
the top tree, whose root `x` is the root of tree 0 of layer 2, and writes `x` to the last 20
bytes of the public key. -/
theorem prepare_top_spec (key : sign.SigningKey) (k : Seeds) (hsk : KeyRel key k)
    (workers : Usize) :
    sign.prepare_top trace.Untimed.Insts.Zpq_blake2_160TraceLaps key workers () ⦃ r =>
      ∃ x, r.2.1 = { key with public_key := r.2.1.public_key, top := r.2.1.top } ∧
        r.2.1.public_key.val = key.public_key.val.setSlice! 20 x.val ∧
        r.2.1.top.val.length = 17 ∧
        (r.2.1.top.val[16]!).val = [x] ∧
        node x = Id.run (xmssRoot Hashes.blake2 k 2 0) ∧
        LowerLevels k { layer := 2, tree := 0, leaf := 0 } (builtHeight k.mode 2) 16
          r.2.1.top.val ⦄ := by
  obtain ⟨mode, sk_seed, sk_prf, public_key, hashes, top⟩ := key
  unfold sign.prepare_top
  cases mode <;>
  · simp only [bind_ok]
    apply WP.spec_bind (Pₘ := fun (_ : Usize) => True)
    · split <;> exact (WP.spec_ok _).mpr trivial
    intro w _
    simp only [top_layer, params_n, lift, bind_ok]
    step with Position.new_spec 2#usize 0#u32 (by decide) as ⟨p, hp⟩
    replace hp : PosRel p { layer := 2, tree := 0, leaf := 0 } := position_top ▸ hp
    have hp3 : p.layer.val < 3 := by rw [hp.layer]; decide
    have hfl : (⟨p.layer.val, hp3⟩ : Fin 3) = 2 := Fin.ext hp.layer
    obtain ⟨⟨⟨levels, tt⟩, sw⟩, heq, hlen, ⟨x, hx, hxn⟩, hlow⟩ := exists_ok_of_spec
      (tree_spec trace.Untimed.Insts.Zpq_blake2_160TraceLaps untimed_lap _ k hsk p hp3 _ ())
    rw [heq]
    simp only [bind_ok]
    rw [hfl] at hlen hx hxn hlow
    rw [positionOf_eq p _ hp hp3] at hlow
    rw [hp.tree] at hxn
    step as ⟨s, index_mut_back, hs1, hs2, hs3⟩
    step with root_spec levels 16 x hlen hx as ⟨a, ha⟩
    step as ⟨s2, hs2v⟩
    exact ⟨x, by rw [hs3, hs2v, ha, Std.Array.val_to_slice], hlen, hx, hxn, hlow⟩

/-! ## The built key -/

/-- Key generation of the specification, from the seeds that `deriveSeeds` returns. -/
theorem keyGen_run (K : Vector UInt8 40) (S : Node) (mode : Mode) (skSeed skPrf : Node)
    (hd : (deriveSeeds Hashes.blake2 K mode).run = (skSeed, skPrf)) :
    Surface.Spec.Concrete.keyGen K S mode =
      { mode, S, skSeed, skPrf,
        root := (xmssRoot Hashes.blake2 { mode, S, skSeed, skPrf } 2 0).run } := by
  have hd' : deriveSeeds Hashes.blake2 K mode = (skSeed, skPrf) := hd
  unfold Surface.Spec.Concrete.keyGen Surface.Spec.keyGen
  simp only [Bind.bind, Pure.pure, Id.run, hd']

/-- **The key that `SigningKey::build` assembles is built, and it is the key of `keyGen`.** -/
theorem key_build_refines : KeyBuildRefines := by
  intro mode seed prf pk_seed workers K hK
  obtain ⟨key0, h0, hm, hs, hp, hnew, hpk0⟩ :=
    exists_ok_of_spec (with_seeds_spec mode seed prf pk_seed)
  have hpks := hashes_new_pk_seed pk_seed key0.hashes hnew
  have hnew0 : hash.Hashes.new key0.hashes.pk_seed = ok key0.hashes := by rw [hpks]; exact hnew
  have hsk0 := keyRel_seedsOf key0 hnew0
  obtain ⟨⟨timings, key, sw⟩, h1, x, hkey, hpk, hlen, hx, hxn, hlow⟩ :=
    exists_ok_of_spec (prepare_top_spec key0 (seedsOf key0) hsk0 workers)
  simp only at hkey hpk hlen hx hxn hlow
  have hh : key.hashes = key0.hashes := by rw [hkey]
  have hmode : key.mode = key0.mode := by rw [hkey]
  have hsks : key.sk_seed = key0.sk_seed := by rw [hkey]
  have hskp : key.sk_prf = key0.sk_prf := by rw [hkey]
  have hseeds : seedsOf key = seedsOf key0 := by simp only [seedsOf, hmode, hsks, hskp, hh]
  have hl0 : key0.public_key.val.length = 40 := by scalar_tac
  have hxl : x.val.length = 20 := by scalar_tac
  refine ⟨key0, key, timings, h0, h1, ⟨by rw [hh]; exact hnew0, ?_, ?_⟩, ?_⟩
  · show nodeAt (ofList key.public_key.val) 0 = _
    rw [hpk, nodeAt_setSlice_before _ _ _ _ (by omega) (by omega), hh, hpks]
    exact hpk0
  · have hskn : KeyRel { key with top := alloc.vec.Vec.new _ } (seedsOf key0) := by
      have := keyRel_seedsOf { key with top := alloc.vec.Vec.new _ } (by rw [hh]; exact hnew0)
      rwa [show seedsOf { key with top := alloc.vec.Vec.new _ } = seedsOf key from rfl,
        hseeds] at this
    obtain ⟨⟨⟨levels', t'⟩, sw'⟩, heq', hlen', ⟨x', hx', hxn'⟩, hlow'⟩ := exists_ok_of_spec
      (tree_spec trace.Untimed.Insts.Zpq_blake2_160TraceLaps untimed_lap _ (seedsOf key0) hskn
        { layer := 2#usize, tree := 0#u32, leaf := 0#u32 } (by decide) workers ())
    have hlv : levels' = key.top := by
      apply alloc.vec.Vec.ext
      exact levels_unique (seedsOf key0) { layer := 2, tree := 0, leaf := 0 }
        (builtHeight (seedsOf key0).mode 2) 16 (Bonsai.builtHeight_le _ _) _ _ hlen' hlen x' x
        hx' hx (hxn'.trans hxn.symm) hlow' hlow
    exact ⟨workers, t', by rw [heq', hlv]⟩
  · rw [keyGen_run K (node pk_seed) (modeOf mode) (node seed) (node prf) hK]
    have hroot : nodeAt (ofArray key.public_key) 20 = node x := by
      show nodeAt (ofList key.public_key.val) 20 = _
      have e := nodeAt_setSlice_inside key0.public_key.val x.val 20 0 (by omega) (by omega)
      rw [hpk, e, nodeAt_node]
    have hk0 : seedsOf key0 =
        { mode := modeOf mode
          S := node pk_seed
          skSeed := node seed
          skPrf := node prf } := by
      simp only [seedsOf, hm, hs, hp, hpks]
    simp only [secretKeyOf, hroot, hseeds, hxn, hk0]

end Refinement
