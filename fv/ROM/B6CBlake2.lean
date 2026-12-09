import Surface.Compression

/-!
# B6-C: the composition is BLAKE2

`Surface/Compression.lean` composes BLAKE2 from a compression function exactly as
`Surface/Blake2.lean` does: with the compression function `F` of RFC 7693 in place of the ideal
one, `hashWith` is `Blake2.hash`, and `Spec.Hashes.compression` is `Spec.Hashes.blake2`.

Plan: `fv/plans/stretch-b6.md` (model).

- `F_counter_mod`: `F` reads the counter modulo `2 ^ (2 * w)`, for BLAKE2s and BLAKE2b.
- `compressBlocksWith_F`, `hashWith_F`: the loop and the digest with `F` are those of
  `Surface/Blake2.lean`.
- `hashes_compression_F`: the four primitives built from `F` are `Spec.Hashes.blake2`.
-/

namespace ROM.B6C

open Surface Surface.Spec Surface.Blake2 Surface.Compression

open Surface.Blake2.Word (w ofNat)

variable {W : Type} [Word W]

/-- `F` depends on the counter only through the words `ofNat t` and `ofNat (t >>> w)`. -/
theorem F_congr_counter (h : Vector W 8) (m : Vector W 16) {t t' : Nat} (f : Bool)
    (h₁ : (ofNat t : W) = ofNat t') (h₂ : (ofNat (t >>> w W) : W) = ofNat (t' >>> w W)) :
    F h m t f = F h m t' f := by
  unfold F
  rw [h₁, h₂]

/-- BLAKE2s: `F` reads the counter modulo `2 ^ 64`. -/
theorem F_counter_mod_s (h : Vector UInt32 8) (m : Vector UInt32 16) (t : Nat) (f : Bool) :
    F h m (t % 2 ^ (2 * w UInt32)) f = F h m t f := by
  apply F_congr_counter
  · show UInt32.ofNat (t % 2 ^ 64) = UInt32.ofNat t
    rw [← UInt32.ofNat_mod_size (x := t % 2 ^ 64), ← UInt32.ofNat_mod_size (x := t)]
    congr 1
    omega
  · show UInt32.ofNat ((t % 2 ^ 64) >>> 32) = UInt32.ofNat (t >>> 32)
    rw [← UInt32.ofNat_mod_size (x := (t % 2 ^ 64) >>> 32), ← UInt32.ofNat_mod_size (x := t >>> 32)]
    congr 1
    simp only [Nat.shiftRight_eq_div_pow]
    omega

/-- BLAKE2b: `F` reads the counter modulo `2 ^ 128`. -/
theorem F_counter_mod_b (h : Vector UInt64 8) (m : Vector UInt64 16) (t : Nat) (f : Bool) :
    F h m (t % 2 ^ (2 * w UInt64)) f = F h m t f := by
  apply F_congr_counter
  · show UInt64.ofNat (t % 2 ^ 128) = UInt64.ofNat t
    rw [← UInt64.ofNat_mod_size (x := t % 2 ^ 128), ← UInt64.ofNat_mod_size (x := t)]
    congr 1
    omega
  · show UInt64.ofNat ((t % 2 ^ 128) >>> 64) = UInt64.ofNat (t >>> 64)
    rw [← UInt64.ofNat_mod_size (x := (t % 2 ^ 128) >>> 64), ← UInt64.ofNat_mod_size (x := t >>> 64)]
    congr 1
    simp only [Nat.shiftRight_eq_div_pow]
    omega

/-- The compression function `F` of `Surface/Blake2.lean` as a compression function of
`Surface/Compression.lean`, in `Id`. -/
def realF (x : Input W) : Id (Vector W 8) := pure (F x.h x.m x.t x.f)

/-- The loop with `F` is `Blake2.compressBlocks`, for a word type whose `F` reads the counter
modulo `2 ^ (2 * w)`. -/
theorem compressBlocksWith_F (hF : ∀ (h : Vector W 8) (m : Vector W 16) (t : Nat) (f : Bool),
      F h m (t % 2 ^ (2 * w W)) f = F h m t f)
    (h : Vector W 8) (t tLast : Nat) (d : List (Vector W 16)) :
    compressBlocksWith realF h t tLast d = pure (compressBlocks h t tLast d) := by
  induction d generalizing h t with
  | nil => rfl
  | cons di d ih =>
    cases d with
    | nil => simp [compressBlocksWith, compressBlocks, realF, counter, hF]
    | cons e es =>
      rw [compressBlocksWith.eq_3 _ _ _ _ _ _ (by simp), compressBlocks.eq_3 _ _ _ _ _ (by simp)]
      simp [realF, counter, hF, ih]

/-- `hashWith` with `F` is `Blake2.hash`. -/
theorem hashWith_F (hF : ∀ (h : Vector W 8) (m : Vector W 16) (t : Nat) (f : Bool),
      F h m (t % 2 ^ (2 * w W)) f = F h m t f)
    (nn : Nat) (key msg : Array UInt8) :
    hashWith (m := Id) (W := W) realF nn key msg = pure (Blake2.hash W nn key msg) := by
  simp only [hashWith, BLAKE2With, compressBlocksWith_F hF]
  rfl

/-- BLAKE2s from `F` is `Blake2.blake2s`. -/
theorem hashWith_F_s (nn : Nat) (key msg : Array UInt8) :
    hashWith (m := Id) (W := UInt32) realF nn key msg = pure (blake2s nn key msg) :=
  hashWith_F F_counter_mod_s nn key msg

/-- BLAKE2b from `F` is `Blake2.blake2b`. -/
theorem hashWith_F_b (nn : Nat) (key msg : Array UInt8) :
    hashWith (m := Id) (W := UInt64) realF nn key msg = pure (blake2b nn key msg) :=
  hashWith_F F_counter_mod_b nn key msg

/-- The compression oracles answered by `F`, in `Id`. -/
instance realQuery : HasQuery compSpec Id where
  query
    | .blake2s x => realF x
    | .blake2b x => realF x

/-- **The composition is BLAKE2.** The four primitives of `Spec.Hashes.compression`, with the
compression oracles answered by `F`, are `Spec.Hashes.blake2`. -/
theorem hashes_compression_F : (Hashes.compression : Hashes Id) = Hashes.blake2 := by
  have hs : ∀ input : Bytes, hashWith (m := Id) compressS 32 #[] input =
      pure (blake2s 32 #[] input) := fun input => hashWith_F_s 32 #[] input
  have hb : ∀ key input : Bytes, hashWith (m := Id) compressB 64 key input =
      pure (blake2b 64 key input) := fun key input => hashWith_F_b 64 key input
  simp only [Hashes.compression, Hashes.blake2, hs, hb]
  rfl

end ROM.B6C
