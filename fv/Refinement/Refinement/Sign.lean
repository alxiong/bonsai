import Refinement.SignLayers

/-!
# Refinement of the signer

Plan: `fv/plans/rust-refinement.md`, RB-SIGN step 3.

`sign_refines` proves the statement `SignRefines` of `Refinement/SignerStatement.lean`: for every
built key, `sign::sign_honest` in `src/sign.rs`, which writes the signature that
`SigningKey::sign` returns, writes bytes that decode to the signature of
`Surface.Spec.Concrete.sign`, and it panics when the specification returns `none`.

- `sign_found_spec`: `sign::sign_found` writes the randomizer, the FORS proofs of `fors_sign`
  and the three layers of `sign_found_loop_spec`, and the buffer decodes to the signature with
  these fields.
- `sign_run`: the signer of the specification as the randomizer search followed by the FORS
  signature and `signLayers`.
- `sign_refines`: the randomizer search (`randomizer_spec`), then `sign_found_spec`.

A step of the Rust signer either returns or fails an assertion, and the lemmas of the Aeneas
library are about models that return. `ReturnsOrAsserts` states both outcomes of
`sign::sign_found`, and `returnsOrAsserts_bind` passes a step that returns.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open Surface.Spec Bonsai.SpecLemmas
open zpq_blake2_160

/-! ## Models that return or fail an assertion -/

/-- The model `m` returns a value `v` with `Q (some v)`, or it fails an assertion and `Q none`
holds. -/
def ReturnsOrAsserts {α : Type} (m : Result α) (Q : Option α → Prop) : Prop :=
  (∃ v, m = ok v ∧ Q (some v)) ∨ (m = fail .assertionFailure ∧ Q none)

/-- A step that returns, before a model that returns or fails an assertion. -/
theorem returnsOrAsserts_bind {α β : Type} (m : Result α) (f : α → Result β)
    (Q : Option β → Prop) (h : m ⦃ v => ReturnsOrAsserts (f v) Q ⦄) :
    ReturnsOrAsserts (m >>= f) Q := by
  obtain ⟨v, hv, hf⟩ := exists_ok_of_spec h
  rw [hv]
  simpa using hf

/-! ## `sign_found` -/

/-- `sign::sign_found` with the honest counter rule and no clock, for a built key, a randomizer
and the digest `D` of an accepted position. If the three layers of the specification exist, it
returns, and the buffer decodes to the signature with the randomizer, the FORS proofs of
`forsSign` and these layers. If a counter search of the specification is exhausted, it fails an
assertion. -/
theorem sign_found_spec (signer : sign.SigningKey) (k : Seeds) (hsk : KeyRel signer k)
    (htop : TopLevels signer k) (randomizer : Std.Array U8 20#usize)
    (digest : hash.MessageDigest) (D : Vector UInt8 64) (hdig : DigestRel digest D)
    (hacc : acceptsPosition k.mode (positionJ D) = true) (timings : trace.SignTrace)
    (out : Std.Array U8 7812#usize) (secret : Std.Array U8 20#usize) :
    ReturnsOrAsserts (sign.sign_found sign.Honest.Insts.Zpq_blake2_160SignCounterRule
      trace.Untimed.Insts.Zpq_blake2_160TraceLaps signer randomizer digest () () timings out
      secret) fun r =>
      match signLayers k (positionJ D)
        (forsSign Hashes.blake2 k (position 0 (positionJ D)) (forsIndices D)).run.1 with
      | none => r = none
      | some (l0, l1, l2) => ∃ timings' out' secret',
        r = some ((), timings', out', secret') ∧
        Signature.decode (ofArray out') = some
          { R := node randomizer
            fors := (forsSign Hashes.blake2 k (position 0 (positionJ D)) (forsIndices D)).run.2
            layer0 := l0, layer1 := l1, layer2 := l2 } := by
  unfold sign.sign_found
  simp only [fors_bytes, signature_bytes, params_n, lift, bind_ok,
    trace.Untimed.Insts.Zpq_blake2_160TraceLaps.lap]
  have hlen3 : Slice.len (Array.to_slice params.HEIGHTS) = 3#usize := by
    simp only [global_simps]
    scalar_tac
  rw [hlen3]
  apply returnsOrAsserts_bind
  step as ⟨sb, hs1, hs2, hs3⟩
  obtain ⟨s, index_mut_back⟩ := sb
  simp only at hs1 hs2 hs3 ⊢
  apply returnsOrAsserts_bind
  step as ⟨s2, hs2v⟩
  subst hs2v
  apply returnsOrAsserts_bind
  step as ⟨i1, hi1⟩
  apply returnsOrAsserts_bind
  step as ⟨sb3, ht1, ht2, ht3⟩
  obtain ⟨s3, index_mut_back1⟩ := sb3
  simp only at ht1 ht2 ht3 ⊢
  have hs3960 : s3.len = 3960#usize := by scalar_tac
  apply returnsOrAsserts_bind
  simp only [core.array.TryFromMutArraySlice.try_from]
  rw [dite_eq_left hs3960, WP.spec_ok]
  apply returnsOrAsserts_bind
  simp only [core.result.Result.unwrap.mut, WP.spec_ok]
  have hleaves : ∀ t < 18, digest.fors_leaves.val[t]!.val < 1024 := fun t ht => by
    rw [hdig.1 t ht]
    exact bits_lt _ _ 10
  apply returnsOrAsserts_bind
  step with fors_sign_spec signer k hsk digest hleaves _ secret (forsIndices D)
    as ⟨res, hpk, hproofs⟩
  obtain ⟨signed, fors1, secret1⟩ := res
  simp only at hpk hproofs
  apply returnsOrAsserts_bind
  step as ⟨offset, hoffset⟩
  have hoff : offset = 3980#usize := by scalar_tac
  subst hoff
  -- The buffer before the layers: the randomizer, then the FORS proofs.
  have hol : out.val.length = 7812 := by scalar_tac
  have hrl : randomizer.val.length = 20 := by scalar_tac
  have hfl : fors1.val.length = 3960 := by scalar_tac
  have hbuf : (index_mut_back1 (if fors1.length = s3.length then
      Slice.from fors1.val (by scalar_tac) else s3)).val =
      (out.val.setSlice! 0 randomizer.val).setSlice! 20 fors1.val := by
    have : fors1.length = s3.length := by scalar_tac
    rw [ht3, hs3]
    simp [this]
  generalize index_mut_back1 (if fors1.length = s3.length then
      Slice.from fors1.val (by scalar_tac) else s3) = buf at hbuf ⊢
  have hml : (out.val.setSlice! 0 randomizer.val).length = 7812 := by
    rw [List.length_setSlice!, hol]
  have hbR : nodeAt (ofList buf.val) 0 = node randomizer := by
    have e := nodeAt_setSlice_inside out.val randomizer.val 0 0 (by omega) (by omega)
    rw [hbuf, nodeAt_setSlice_before _ _ _ _ (by omega) (by omega), e, nodeAt_node]
  have hbF : ∀ x, x + 20 ≤ 3960 → nodeAt (ofList buf.val) (20 + x) = nodeAt (ofList fors1.val) x :=
    fun x hx => by
      rw [hbuf, nodeAt_setSlice_inside _ _ _ _ (by omega) (by omega)]
  have hJ : u32 digest.index = positionJ D := hdig.2.2
  rw [hJ] at hpk hproofs
  have hloop := sign_found_loop_spec signer k hsk htop (positionJ D) hacc timings.wots_search_ns
    timings.wots_tries timings.wots_chains_ns timings.lower_trees timings.paths_ns buf signed
    digest.index hJ
  rw [hpk] at hloop
  cases hsl : signLayers k (positionJ D)
      (forsSign Hashes.blake2 k (position 0 (positionJ D)) (forsIndices D)).run.1 with
  | none =>
    rw [hsl] at hloop
    simp only at hloop ⊢
    exact Or.inr ⟨by simp [hloop], rfl⟩
  | some x =>
    obtain ⟨l0, l1, l2⟩ := x
    rw [hsl] at hloop
    obtain ⟨a4, a5, a6, a7, i', out', offset', heq, hoff', htake, hr0, hr1, hr2⟩ := hloop
    have ho' : offset' = 7812#usize := by scalar_tac
    subst ho'
    refine Or.inl ⟨((), ({ randomizer_ns := timings.randomizer_ns
                           randomizer_tries := timings.randomizer_tries
                           fors_ns := 0#u64
                           wots_search_ns := a4
                           wots_tries := a5
                           wots_chains_ns := a6
                           lower_trees := a7
                           paths_ns := i' } : trace.SignTrace), out', secret1), ?_, _, _, _,
      rfl, ?_⟩
    · simp [heq, massert]
    have hR : nodeAt (ofList out'.val) 0 = node randomizer := by
      rw [nodeAt_of_take_eq _ _ 3980 0 htake (by omega), hbR]
    have hF : ∀ x, x + 20 ≤ 3960 → nodeAt (ofList out'.val) (20 + x) =
        nodeAt (ofList fors1.val) x := fun x hx => by
      rw [nodeAt_of_take_eq _ _ 3980 _ htake (by omega), hbF x hx]
    unfold Signature.decode
    rw [ite_eq_left
      (by simp [Bonsai.Sizes.signatureBytes_val] : (ofArray out').size = signatureBytes)]
    simp only [Option.some.injEq, Signature.mk.injEq]
    refine ⟨hR, ?_, hr0, hr1, hr2⟩
    apply Vector.ext
    intro t ht
    have ht18 : t < 18 := ht
    obtain ⟨hsec, hsib⟩ := hproofs t ht
    have hidx : (forsIndices D)[t] = digest.fors_leaves.val[t]!.val := by
      rw [hdig.1 t ht, forsIndices, Vector.getElem_ofFn]
    have hlt : (forsIndices D)[t] < 1024 := by rw [hidx]; exact hleaves t ht
    rw [Vector.getElem_ofFn, forsSign_snd_getElem _ _ _ _ t ht]
    simp only [ForsProof.read, ForsProof.mk.injEq]
    refine ⟨?_, ?_⟩
    · show nodeAt (ofList out'.val) (20 + 220 * t) = _
      rw [hF _ (by omega), hsec, hidx]
      rfl
    · apply Vector.ext
      intro j hj
      have hj10 : j < 10 := hj
      rw [Vector.getElem_ofFn, forsTree_path k _ t _ j hlt hj, hidx]
      show nodeAt (ofList out'.val) (20 + 220 * t + 20 * (1 + j)) = _
      rw [Nat.add_assoc, hF _ (by omega)]
      exact hsib j hj


/-! ## The signer -/

/-- The signer of the specification: the randomizer search, then the FORS signature and the
three layers at the position of the digest. -/
theorem sign_run (sk : SecretKey) (M : Bytes) :
    Surface.Spec.Concrete.sign sk M =
      match (findRandomizer Hashes.blake2 sk M).run with
      | none => none
      | some (_, R, D) =>
        match signLayers sk.toSeeds (positionJ D)
          (forsSign Hashes.blake2 sk.toSeeds (position 0 (positionJ D)) (forsIndices D)).run.1 with
        | none => none
        | some (l0, l1, l2) =>
          some { R, fors := (forsSign Hashes.blake2 sk.toSeeds (position 0 (positionJ D))
            (forsIndices D)).run.2, layer0 := l0, layer1 := l1, layer2 := l2 } := by
  unfold Surface.Spec.Concrete.sign Surface.Spec.sign signDetail signLayers
  simp only [Bind.bind, Pure.pure, Id.run]
  generalize findRandomizer Hashes.blake2 sk M = fr
  cases fr with
  | none => rfl
  | some x =>
    obtain ⟨rc, R, D⟩ := x
    simp only
    generalize forsSign Hashes.blake2 sk.toSeeds (position 0 (positionJ D)) (forsIndices D) = fs
    obtain ⟨V0, fors⟩ := fs
    simp only
    generalize xmssSign Hashes.blake2 sk.toSeeds (position 0 (positionJ D)) V0 = x0
    cases x0 with
    | none => rfl
    | some x =>
      obtain ⟨layer0, V1⟩ := x
      simp only
      generalize xmssSign Hashes.blake2 sk.toSeeds (position 1 (position 0 (positionJ D)).tree)
        V1 = x1
      cases x1 with
      | none => rfl
      | some x =>
        obtain ⟨layer1, V2⟩ := x
        simp only
        generalize xmssSign Hashes.blake2 sk.toSeeds
          (position 2 (position 1 (position 0 (positionJ D)).tree).tree) V2 = x2
        cases x2 with
        | none => rfl
        | some x => rfl

/-- A built key holds the levels of the top tree. -/
theorem topLevels_of_keyBuilt (signer : sign.SigningKey) (h : KeyBuilt signer) :
    TopLevels signer (seedsOf signer) := by
  obtain ⟨hnew, -, workers, tt, htree⟩ := h
  have hsk : KeyRel { signer with top := alloc.vec.Vec.new _ } (seedsOf signer) :=
    keyRel_seedsOf { signer with top := alloc.vec.Vec.new _ } hnew
  have ht := tree_spec trace.Untimed.Insts.Zpq_blake2_160TraceLaps untimed_lap _ (seedsOf signer)
    hsk { layer := 2#usize, tree := 0#u32, leaf := 0#u32 } (by decide) workers ()
  rw [htree, WP.spec_ok] at ht
  exact ht

/-- A built key holds the secret key `secretKeyOf`. -/
theorem skRel_of_keyBuilt (signer : sign.SigningKey) (h : KeyBuilt signer) :
    SkRel signer (secretKeyOf signer) := by
  refine ⟨keyRel_seedsOf signer h.1, ?_⟩
  simp only [pkOf, SecretKey.publicKey, secretKeyOf, seedsOf, h.2.1]

/-- **The Rust signer computes the signature of the specification.** For every built key,
`sign::sign_honest` writes bytes that decode to the signature of `Surface.Spec.Concrete.sign`,
and it fails an assertion when the specification returns `none`. -/
theorem sign_refines : SignRefines := by
  intro signer message timings out secret hbuilt
  have hsk := keyRel_seedsOf signer hbuilt.1
  have hrel := skRel_of_keyBuilt signer hbuilt
  have htop := topLevels_of_keyBuilt signer hbuilt
  obtain ⟨hsome, hnone⟩ := randomizer_spec signer (secretKeyOf signer) hrel message
  rw [sign_run]
  cases hfr : (findRandomizer Hashes.blake2 (secretKeyOf signer) (ofSlice message)).run with
  | none =>
    simp only
    unfold sign.sign_honest sign.sign_message
    simp [hnone hfr]
  | some x =>
    obtain ⟨c, R, D⟩ := x
    obtain ⟨r, digest, tries, heq, hr, hd⟩ := hsome c R D hfr
    obtain ⟨-, -, hacc⟩ := findRandomizer_eq_some Hashes.blake2 _ _ c R D hfr
    subst hr
    have hf := sign_found_spec signer (seedsOf signer) hsk htop r digest D hd hacc
      { timings with randomizer_ns := 0#u64, randomizer_tries := tries } out secret
    simp only
    cases hsl : signLayers (seedsOf signer) (positionJ D)
        (forsSign Hashes.blake2 (seedsOf signer) (position 0 (positionJ D))
          (forsIndices D)).run.1 with
    | none =>
      rw [hsl] at hf
      rcases hf with ⟨v, -, hq⟩ | ⟨hfail, -⟩
      · cases hq
      · have hsl' : signLayers (secretKeyOf signer).toSeeds (positionJ D)
            (forsSign Hashes.blake2 (secretKeyOf signer).toSeeds (position 0 (positionJ D))
              (forsIndices D)).run.1 = none := hsl
        rw [hsl']
        simp only
        unfold sign.sign_honest sign.sign_message
        simp [heq, hfail, trace.Untimed.Insts.Zpq_blake2_160TraceLaps.lap]
    | some ls =>
      obtain ⟨l0, l1, l2⟩ := ls
      rw [hsl] at hf
      have hsl' : signLayers (secretKeyOf signer).toSeeds (positionJ D)
          (forsSign Hashes.blake2 (secretKeyOf signer).toSeeds (position 0 (positionJ D))
            (forsIndices D)).run.1 = some (l0, l1, l2) := hsl
      rw [hsl']
      simp only
      rcases hf with ⟨v, hv, t', o', s', hvq, hdec⟩ | ⟨-, hq⟩
      · obtain rfl : v = ((), t', o', s') := by simpa using hvq
        refine ⟨t', o', s', ?_, hdec⟩
        unfold sign.sign_honest sign.sign_message
        simp [heq, hv, trace.Untimed.Insts.Zpq_blake2_160TraceLaps.lap]
      · obtain ⟨_, _, _, h, -⟩ := hq
        cases h

end Refinement
