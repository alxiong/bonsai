import Refinement.KeyBuild
import Refinement.Encode

/-!
# Key generation from the 40-byte secret

Plan: `fv/plans/rust-refinement.md`, RB-SIGN step 3.

`SigningKey::build` in `src/sign.rs` calls `sign::key_gen` with the secret it wipes on drop and
with three zeroed slots that wipe on drop. `key_gen` derives SK.seed and SK.prf into two of the
slots (`derive_secrets`), wipes the secret and the slot of the tags, makes the key (`with_seeds`),
wipes the two seed slots and builds the top tree (`prepare_top`).

This file proves the two statements of `Refinement/SignerStatement.lean` about it:

- `key_gen_refines : KeyGenRefines`: the key is built, it is the key of `keyGen`, its public key
  is the encoding of the specification's, and every slot ends zeroed;
- `signer_refines : SignerRefines`: `sign::sign_honest` on that key writes the encoding of the
  specification's signature, or fails an assertion when the specification returns `none`.

The derivation is BLAKE2b-512 keyed by the 40-byte secret, of the key label, the mode byte, the
role byte and the parameter hash, cut to 20 bytes (`derive_secret_spec`), the definition of
`deriveSeeds` (`derive_secrets_spec`). The parameter hash is BLAKE2b-512 of
`PUBLISHED_PARAMETER_BLOCK`, whose bytes are those of `parameterBlock`
(`published_parameter_block`).
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open Surface.Spec Bonsai.SpecLemmas
open zpq_blake2_160

/-! ## Constants -/

/-- The Rust key label is the specification's key label. -/
theorem key_label : ofSlice params.KEY_LABEL = keyLabel := by
  simp only [global_simps]
  rfl

set_option maxRecDepth 10000 in
/-- The parameter block that the Rust derivation hashes is the specification's. -/
theorem published_parameter_block :
    ofArray params.PUBLISHED_PARAMETER_BLOCK = parameterBlock := by
  simp only [global_simps]
  rfl

/-- The mode byte of a Rust key mode is the specification's. -/
theorem mode_byte (mode : sign.KeyMode) :
    byte (UScalar.cast .U8 (read_discriminant mode)) = (modeOf mode).byte := by
  cases mode <;> rfl

/-! ## The derivation -/

/-- `derive_secret` writes the first 20 bytes of BLAKE2b-512 keyed by the secret, of the key
label, the mode byte, the role byte and the parameters. -/
@[step]
theorem derive_secret_spec (key : Std.Array U8 40#usize) (mode : sign.KeyMode) (role : U8)
    (parameters : Std.Array U8 64#usize) (tag : Std.Array U8 64#usize)
    (secret : Std.Array U8 20#usize) :
    sign.derive_secret key mode role parameters tag secret ⦃ r =>
      node r.2 = first20 (Surface.Blake2.blake2b 64 (ofArray key)
        (keyLabel ++ #[(modeOf mode).byte, byte role] ++ ofArray parameters)) ⦄ := by
  have hl : (ofSlice params.KEY_LABEL).size = 19 := by rw [key_label]; rfl
  have hl' : ¬ params.KEY_LABEL.length = 0 := by
    rw [← size_ofSlice, hl]; decide
  unfold sign.derive_secret primitive.keyed_blake2b_512_into
  simp only [hl', ↓reduceIte]
  step*
  · simp_all [global_simps]
  · simp_all [global_simps]
  · have hmsg : ofSlice params.KEY_LABEL ++ ofSlices s2.val =
        keyLabel ++ #[(modeOf mode).byte, byte role] ++ ofArray parameters := by
      rw [key_label, s2_post, s_post, s1_post, ← mode_byte mode, ← i_post]
      simp [ofSlices, ofArray, ofList, Std.Array.to_slice]
    rw [hmsg] at s4_post
    have hlen : s4.val.length = 20 := by simp_all [global_simps]
    have hv : (to_slice_mut_back s5).val = s4.val := by
      rw [to_slice_mut_back_post, s5_post, Std.Array.from_slice_val _ _ (by scalar_tac)]
    apply Vector.ext
    intro j hj
    simp only [node, first20, Vector.getElem_ofFn, Vector.getElem_mk]
    simp [ofArray, ofList, hv, s4_post, global_simps]

/-- `derive_secrets` writes SK.seed and SK.prf of `deriveSeeds` for the secret and the mode. -/
@[step]
theorem derive_secrets_spec (key : Std.Array U8 40#usize) (mode : sign.KeyMode)
    (tag : Std.Array U8 64#usize) (seed prf : Std.Array U8 20#usize) :
    sign.derive_secrets key mode tag seed prf ⦃ r =>
      (deriveSeeds Hashes.blake2 (secretOf key) (modeOf mode)).run = (node r.2.1, node r.2.2) ⦄ := by
  unfold sign.derive_secrets primitive.blake2b_512
  step*
  have hp : ofSlices s1.val = parameterBlock := by
    rw [s1_post, s_post, ← published_parameter_block]
    simp [ofSlices, ofArray, Std.Array.to_slice]
  rw [hp, ofArray_toArray] at tag1_post tag2_post
  rw [tag1_post, tag2_post]
  rfl

/-! ## The generated key -/

/-- Forty bytes are the node at offset 0 followed by the node at offset 20. -/
theorem nodeAt_split (a : Array UInt8) (h : a.size = 40) :
    (nodeAt a 0).toArray ++ (nodeAt a 20).toArray = a := by
  apply Array.ext
  · simp [h]
  · intro i h1 h2
    have hs : (nodeAt a 0).toArray.size = 20 := by simp
    by_cases hi : i < 20
    · rw [Array.getElem_append_left (by rw [hs]; exact hi)]
      simp [nodeAt, Array.getD, h2]
    · rw [Array.getElem_append_right (by rw [hs]; omega)]
      have e : 20 + (i - 20) = i := by omega
      simp [nodeAt, Array.getD, e, h2]

/-- **The key that `SigningKey::build` generates from the 40-byte secret is the key of
`keyGen`.** -/
theorem key_gen_refines : KeyGenRefines := by
  intro mode secret pk_seed workers tag seed prf
  obtain ⟨⟨tag1, seed1, prf1⟩, hd, hds⟩ :=
    exists_ok_of_spec (derive_secrets_spec secret mode tag seed prf)
  obtain ⟨key0, key, timings, h0, h1, hbuilt, hkey⟩ :=
    key_build_refines mode seed1 prf1 pk_seed workers (secretOf secret) hds
  refine ⟨key, { secrets_ns := 0#u64, top := timings }, ?_, hbuilt, hkey, ?_⟩
  · unfold sign.key_gen
    simp [hd, h0, h1, primitive.wipe, trace.Untimed.Insts.Zpq_blake2_160TraceLaps.lap]
  · rw [← hkey]
    have hpk0 := hbuilt.2.1
    simp only [SecretKey.publicKey, PublicKey.encode, secretKeyOf, seedsOf]
    rw [← hpk0, nodeAt_split _ (by simp)]
/-- **The Rust signer computes the signature of the specification, from the 40-byte secret to
the signature bytes.** -/
theorem signer_refines : SignerRefines := by
  intro mode secret pk_seed workers tag seed prf message timings out slot
  obtain ⟨key, kt, hk, hbuilt, hkey, -⟩ :=
    key_gen_refines mode secret pk_seed workers tag seed prf
  refine ⟨key, kt, _, hk, ?_⟩
  split
  · rename_i σ hσ
    exact sign_encodes key message timings out slot σ hbuilt (by rw [hkey]; exact hσ)
  · rename_i hσ
    have hs := sign_refines key message timings out slot hbuilt
    rw [hkey, hσ] at hs
    exact hs

end Refinement
