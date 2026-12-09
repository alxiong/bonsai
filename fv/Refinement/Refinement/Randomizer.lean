import Refinement.Paths
import Refinement.Search

/-!
# Refinement of the randomizer search

`SigningKey::randomizer` in `src/sign.rs` tries counters from zero until the position of the
message digest is one the key signs at. This file proves that it computes `findRandomizer`, the
search of the specification: the same randomizer and digest when a counter is accepted, and a
panic when the specification's search is exhausted.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open Surface.Spec Bonsai.SpecLemmas
open zpq_blake2_160

/-- The Rust signing key `signer` holds the secret key `sk`: its seeds, and its public key. -/
structure SkRel (signer : sign.SigningKey) (sk : SecretKey) : Prop where
  seeds : KeyRel signer sk.toSeeds
  pk : pkOf signer.public_key = sk.publicKey

/-- The Rust mask of pruned position bits is the specification's. -/
theorem pruned_position_bits : u32 params.PRUNED_POSITION_BITS = prunedPositionBits := by
  simp only [global_simps]
  rfl

/-- `SigningKey::randomizer_prefix` holds SK.prf as the key, and the randomizer input before the
counter: the public seed, the message label and the message. -/
theorem randomizer_prefix_spec (signer : sign.SigningKey) (message : Slice U8) :
    sign.SigningKey.randomizer_prefix signer message =
      ok (signer.sk_prf, signer.hashes.pk_seed.val ++ (params.MESSAGE_LABEL.val ++ message.val)) := by
  unfold sign.SigningKey.randomizer_prefix primitive.KeyedPrefix.new
  simp [lift]
  rfl

/-- The randomizer of counter `c` in the specification, from the tag of the Rust search. -/
theorem randomizer_eq (signer : sign.SigningKey) (sk : SecretKey) (h : SkRel signer sk)
    (message : Slice U8) (c : UInt32) (tagBytes : Bytes)
    (ht : tagBytes = ofList (signer.hashes.pk_seed.val ++
      (params.MESSAGE_LABEL.val ++ message.val)) ++ be32 c) :
    (Vector.ofFn fun i : Fin 20 =>
        (Surface.Blake2.blake2b 64 (ofArray signer.sk_prf) tagBytes)[i.val]) =
      Id.run (Hashes.blake2.randomizer sk.skPrf sk.S (ofSlice message) c) := by
  have h1 : ofArray signer.sk_prf = sk.skPrf.toArray := by rw [← h.seeds.skPrf]; rfl
  have h2 : ofList signer.hashes.pk_seed.val = sk.S.toArray := by
    rw [← h.seeds.hashes.pk_seed]; rfl
  have h3 : ofList params.MESSAGE_LABEL.val = messageLabel := message_label
  rw [ht, h1]
  simp [Hashes.randomizer, Hashes.query, Call.point, Hashes.blake2, first20, h2, h3, ofSlice]

/-- The Rust digest `digest` holds what the signer reads from the specification's digest `D`:
the eighteen FORS indices, no grinding bits and the position J. -/
def DigestRel (digest : hash.MessageDigest) (D : Vector UInt8 64) : Prop :=
  (∀ t < 18, digest.fors_leaves.val[t]!.val = bits D.toArray (10 * t) 10) ∧
  digest.grind = 0#u32 ∧ u32 digest.index = positionJ D

/-- The candidate of the specification for one counter: accepted exactly when the key accepts
the position of its digest. -/
theorem randomizerCandidate_run (sk : SecretKey) (M : Bytes) (c : UInt32) :
    Id.run (randomizerCandidate Hashes.blake2 sk M c) =
      if acceptsPosition sk.mode (positionJ (Id.run (messageDigest Hashes.blake2
        (Id.run (Hashes.blake2.randomizer sk.skPrf sk.S M c)) sk.publicKey M))) then
        some (Id.run (Hashes.blake2.randomizer sk.skPrf sk.S M c),
          Id.run (messageDigest Hashes.blake2
            (Id.run (Hashes.blake2.randomizer sk.skPrf sk.S M c)) sk.publicKey M))
      else none := rfl

/-- One iteration of the loop of `SigningKey::randomizer` at the counter `counter`. It computes
the candidate of the specification. If the key accepts its position, the loop ends with the
counter, the randomizer and the digest. Otherwise the loop continues with the next counter, or
panics at the last one. -/
theorem randomizer_body_spec (signer : sign.SigningKey) (sk : SecretKey) (h : SkRel signer sk)
    (message : Slice U8) (mac : primitive.KeyedPrefix)
    (hmac : mac = (signer.sk_prf,
      signer.hashes.pk_seed.val ++ (params.MESSAGE_LABEL.val ++ message.val)))
    (counter : U32) :
    ∃ r digest,
      node r = Id.run (Hashes.blake2.randomizer sk.skPrf sk.S (ofSlice message) (u32 counter)) ∧
      DigestRel digest (Id.run (messageDigest Hashes.blake2 (node r) sk.publicKey
        (ofSlice message))) ∧
      (Id.run (randomizerCandidate Hashes.blake2 sk (ofSlice message) (u32 counter)) ≠ none →
        sign.SigningKey.randomizer_loop.body message mac signer counter =
          ok (done (counter, r, digest.fors_leaves, digest.grind, digest.index))) ∧
      (Id.run (randomizerCandidate Hashes.blake2 sk (ofSlice message) (u32 counter)) = none →
        counter.val < 4294967295 → ∃ c1 : U32, c1.val = counter.val + 1 ∧
          sign.SigningKey.randomizer_loop.body message mac signer counter =
            ok (cont (signer, c1))) ∧
      (Id.run (randomizerCandidate Hashes.blake2 sk (ofSlice message) (u32 counter)) = none →
        ¬ counter.val < 4294967295 →
        sign.SigningKey.randomizer_loop.body message mac signer counter =
          fail .assertionFailure) := by
  subst hmac
  have hfin : primitive.KeyedPrefix.finish (signer.sk_prf,
      signer.hashes.pk_seed.val ++ (params.MESSAGE_LABEL.val ++ message.val))
      (core.num.U32.to_be_bytes counter).to_slice =
      ok (toArray (Surface.Blake2.blake2b 64 (ofArray signer.sk_prf)
        (ofList (signer.hashes.pk_seed.val ++ (params.MESSAGE_LABEL.val ++ message.val)) ++
          be32 (u32 counter))) (by simp)) := by
    unfold primitive.KeyedPrefix.finish
    simp only [ofSlice_to_slice, ofArray_to_be_bytes]
  obtain ⟨r, hr, hrn⟩ := exists_ok_of_spec (truncate_digest_spec (n := 64#usize) (m := 64)
    (Surface.Blake2.blake2b 64 (ofArray signer.sk_prf)
      (ofList (signer.hashes.pk_seed.val ++ (params.MESSAGE_LABEL.val ++ message.val)) ++
        be32 (u32 counter))) (by simp) (by decide))
  rw [randomizer_eq signer sk h message (u32 counter) _ rfl] at hrn
  obtain ⟨digest, hd, hfl, hg, hidx⟩ :=
    exists_ok_of_spec (message_digest_spec r signer.public_key message)
  rw [h.pk] at hfl hidx
  refine ⟨r, digest, hrn, ⟨hfl, hg, hidx⟩, ?_⟩
  have hcand := randomizerCandidate_run sk (ofSlice message) (u32 counter)
  rw [← hrn, ← hidx] at hcand
  have hmode : modeOf signer.mode = sk.mode := h.seeds.mode
  have hmax := u32_max_val
  have hlive : isLive (u32 digest.index) =
      decide (digest.index &&& params.PRUNED_POSITION_BITS = 0#u32) := by
    rw [isLive, ← pruned_position_bits]
    by_cases hz : digest.index &&& params.PRUNED_POSITION_BITS = 0#u32
    · have : u32 digest.index &&& u32 params.PRUNED_POSITION_BITS = 0 := by
        have e : u32 (digest.index &&& params.PRUNED_POSITION_BITS) = u32 0#u32 := by rw [hz]
        exact e
      simp [hz, this]
    · have : u32 digest.index &&& u32 params.PRUNED_POSITION_BITS ≠ 0 := by
        intro e
        apply hz
        have e' : u32 (digest.index &&& params.PRUNED_POSITION_BITS) = u32 0#u32 := e
        have := congrArg UInt32.toBitVec e'
        simp only [toBitVec_u32] at this
        exact (UScalar.eq_equiv_bv_eq _ _).mpr this
      simp [hz, this]
  rw [hcand]
  simp only [ofList_append, Array.append_assoc] at hfin hr
  cases hm : signer.mode with
  | Custody =>
    rw [hm] at hmode
    simp only [← hmode, modeOf, acceptsPosition]
    refine ⟨fun _ => ?_, fun hn => by simp at hn, fun hn => by simp at hn⟩
    unfold sign.SigningKey.randomizer_loop.body
    simp [lift, hfin, hr, hd, hg, massert, hm]
  | Regular =>
    rw [hm] at hmode
    simp only [← hmode, modeOf, acceptsPosition, hlive]
    have hself : ({ signer with mode := sign.KeyMode.Regular } : sign.SigningKey) = signer := by
      cases signer
      simp_all
    by_cases hz : digest.index &&& params.PRUNED_POSITION_BITS = 0#u32
    · refine ⟨fun _ => ?_, fun hn => by simp [hz] at hn, fun hn => by simp [hz] at hn⟩
      unfold sign.SigningKey.randomizer_loop.body
      simp [lift, hfin, hr, hd, hg, massert, hm, hz]
    · refine ⟨fun hn => by simp [hz] at hn, fun _ hlt => ?_, fun _ hge => ?_⟩
      · obtain ⟨c1, hadd, hc1⟩ := exists_ok_of_spec (U32.add_spec (x := counter) (y := 1#u32)
          (by scalar_tac))
        refine ⟨c1, by simpa using hc1, ?_⟩
        have hne : ¬ counter = core.num.U32.MAX := by
          intro e
          rw [e] at hlt
          omega
        unfold sign.SigningKey.randomizer_loop.body
        simp [lift, hfin, hr, hd, hg, massert, hm, hz, hne, hadd, hself]
      · have he : (counter = core.num.U32.MAX) = True := eq_true (by scalar_tac)
        unfold sign.SigningKey.randomizer_loop.body
        simp [lift, hfin, hr, hd, hg, massert, hm, hz, he]

/-- The loop of `SigningKey::randomizer` runs one iteration, then continues or ends. -/
theorem randomizer_loop_unfold (signer : sign.SigningKey) (message : Slice U8)
    (mac : primitive.KeyedPrefix) (counter : U32) :
    sign.SigningKey.randomizer_loop signer message mac counter =
      (do
        let r ← sign.SigningKey.randomizer_loop.body message mac signer counter
        match r with
        | cont (signer1, c1) => sign.SigningKey.randomizer_loop signer1 message mac c1
        | done x => ok x) := by
  unfold sign.SigningKey.randomizer_loop
  rw [loop]
  congr 1
  funext r
  cases r <;> rfl

/-- The loop of `SigningKey::randomizer` from `counter`, with `n = 2^32 - counter` counters
left, is `searchFrom` with the candidates of the specification. -/
theorem randomizer_loop_spec (signer : sign.SigningKey) (sk : SecretKey) (h : SkRel signer sk)
    (message : Slice U8) (mac : primitive.KeyedPrefix)
    (hmac : mac = (signer.sk_prf,
      signer.hashes.pk_seed.val ++ (params.MESSAGE_LABEL.val ++ message.val)))
    (n : Nat) : ∀ counter : U32, n = 2 ^ 32 - counter.val →
    (∀ c R D, Id.run (searchFrom (randomizerCandidate Hashes.blake2 sk (ofSlice message)) n
        (u32 counter)) = some (c, R, D) →
      ∃ c' r digest, sign.SigningKey.randomizer_loop signer message mac counter =
          ok (c', r, digest.fors_leaves, digest.grind, digest.index) ∧
        u32 c' = c ∧ node r = R ∧ DigestRel digest D) ∧
    (Id.run (searchFrom (randomizerCandidate Hashes.blake2 sk (ofSlice message)) n
        (u32 counter)) = none →
      sign.SigningKey.randomizer_loop signer message mac counter = fail .assertionFailure) := by
  induction n with
  | zero =>
    intro counter hn
    exfalso
    scalar_tac
  | succ n ih =>
    intro counter hn
    obtain ⟨r, digest, hr, hdig, hdone, hcont, hfail⟩ :=
      randomizer_body_spec signer sk h message mac hmac counter
    rw [searchFrom_succ, randomizer_loop_unfold]
    cases hat : Id.run (randomizerCandidate Hashes.blake2 sk (ofSlice message) (u32 counter)) with
    | some x =>
      rw [hdone (by simp [hat])]
      refine ⟨?_, by simp⟩
      intro c R D hc
      obtain ⟨rfl, rfl⟩ : u32 counter = c ∧ x = (R, D) := by simpa using hc
      rw [randomizerCandidate_run] at hat
      split at hat
      · obtain ⟨rfl, rfl⟩ : _ = R ∧ _ = D := by simpa using hat
        refine ⟨counter, r, digest, by simp, rfl, hr, ?_⟩
        rw [← hr]
        exact hdig
      · simp at hat
    | none =>
      by_cases hlt : counter.val < 4294967295
      · obtain ⟨c1, hc1, hbody⟩ := hcont hat hlt
        rw [hbody]
        have hi := ih c1 (by scalar_tac)
        rw [u32_succ counter c1 hc1] at hi
        simpa using hi
      · rw [hfail hat hlt]
        have hn0 : n = 0 := by scalar_tac
        subst hn0
        simp [searchFrom]

/-- `SigningKey::randomizer` computes `findRandomizer`: the randomizer and the digest of the
first accepted counter, and a panic when no counter is accepted. -/
theorem randomizer_spec (signer : sign.SigningKey) (sk : SecretKey) (h : SkRel signer sk)
    (message : Slice U8) :
    (∀ c R D, (findRandomizer Hashes.blake2 sk (ofSlice message)).run = some (c, R, D) →
      ∃ r digest tries, sign.SigningKey.randomizer signer message = ok (r, digest, tries) ∧
        node r = R ∧ DigestRel digest D) ∧
    ((findRandomizer Hashes.blake2 sk (ofSlice message)).run = none →
      sign.SigningKey.randomizer signer message = fail .assertionFailure) := by
  obtain ⟨hsome, hnone⟩ := randomizer_loop_spec signer sk h message _ rfl (2 ^ 32) 0#u32
    (by simp)
  have e : sign.SigningKey.randomizer signer message = (do
      let (counter, randomizer, a, i, i1) ← sign.SigningKey.randomizer_loop signer message
        (signer.sk_prf, signer.hashes.pk_seed.val ++ (params.MESSAGE_LABEL.val ++ message.val))
        0#u32
      let i2 ← lift (core.num.U32.saturating_add counter 1#u32)
      ok (randomizer, { fors_leaves := a, grind := i, index := i1 }, i2)) := by
    unfold sign.SigningKey.randomizer
    rw [randomizer_prefix_spec]
    exact bind_ok _ _
  rw [e]
  refine ⟨fun c R D hc => ?_, fun hn => ?_⟩
  · obtain ⟨c', r, digest, hl, -, hr, hd⟩ := hsome c R D hc
    refine ⟨r, digest, core.num.U32.saturating_add c' 1#u32, ?_, hr, hd⟩
    simp [hl, lift]
  · simp [hnone hn]

end Refinement
