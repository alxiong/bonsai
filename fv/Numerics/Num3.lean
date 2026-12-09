import Numerics.Num1
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# NUM3

The constants c, c0 and η of each finish, for both modes.

Plan: `fv/plans/lemmas.md` (concrete bounds).

## The exhaustion part of η (PROB2)

The arithmetic of the exhausted counter searches (`fv/plans/lemmas.md`, PROB2;
`fv/plans/assumptions.md`, exhaustion semantics). A search tries `2^32` counters, and each counter
is accepted with probability `p`. The probability that all fail is `(1 - p)^(2^32)`.

* `pow_le_half_pow`: from `x^m ≤ 1/2` and `m * N ≤ n`, `x^n ≤ (1/2)^N`. The powers are never
  expanded.
* One-time counter search, `p = acceptProb 53 8 232` (NUM1): `(1 - p)^2870 ≤ 1/2`
  (`otsMiss_pow_le_half`, one comparison of two numbers of 459,200 bits by kernel evaluation), so
  `(1 - p)^(2^32) ≤ 2^(-1496504)` (`otsMiss_pow_le`). The exponent `otsExhaustionBits = 1496504`
  is `⌊2^32 / 2870⌋`; the exact value is about `2^(-1496653)`.
* Randomizer search of a regular key, `p = 2^(-9)`: `(1 - 2^(-9))^355 ≤ 1/2`, so
  `(1 - 2^(-9))^(2^32) ≤ 2^(-12098499)` (`randomizerMiss_pow_le`). The exponent
  `randomizerExhaustionBits = 12098499` is `⌊2^32 / 355⌋`; the exact value is about
  `2^(-12114037)`.
* `mul_half_pow_le`: a union over at most `2^a` searches costs `a` bits of the exponent.
  `ots_union_le`: `2^a · (1 - p)^(2^32) ≤ 2^(-(1496504 - a))`. With `a = 33` it covers all
  one-time keys of the hypertree, of which there are fewer than `2^33`
  (`Roadmap.Counts.bonsai_wots_lt`); `ROM/Exhaustion.lean` uses `a = 194`, a union over the
  one-time keys on all paths and all `2^160` nodes that a key could sign.

## The constants of the direct finish

The arithmetic in `ℝ≥0∞` that `ROM/Assembly.lean` uses.

* `custody_linear_eq`: the terms linear in `q` sum to `c · q / 2^160` with `c = 41/8 + 2 / 2^160`.
  Here `41/8 = 3 + 17/8`: one unit for the collisions of F, H and T, one for the digit hash, one
  for the hidden inputs, and `17/8` for FORS coverage. A term `q / 2^320` adds `2^(-160)`; the
  hidden inputs and FORS coverage have one each.
* `custody_eta_le`: for `q ≤ 2^160` and `qs ≤ 2^28`, the two exhaustion terms and the two terms of
  the first digest stage are together at most `2^(-160)`.
* `regular_linear_eq` and `regular_eta_le` are the same for a regular key, with
  `c = 109/16 + 2 / 2^160`. Here `109/16 = 4 + 45/16`: one more unit for the preimage of a derived
  sibling, and `45/16` for FORS coverage.
-/

namespace Numerics.Num3

open Numerics.Num1

/-! ## Powers of a miss probability -/

/-- If `x^m ≤ 1/2` for some `x` in `[0, 1]`, then `x^n ≤ (1/2)^N` whenever `m * N ≤ n`. -/
theorem pow_le_half_pow {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) {m N n : ℕ} (hm : x ^ m ≤ 1 / 2)
    (hn : m * N ≤ n) : x ^ n ≤ (1 / 2) ^ N :=
  calc x ^ n ≤ x ^ (m * N) := pow_le_pow_of_le_one h0 h1 hn
    _ = (x ^ m) ^ N := pow_mul x m N
    _ ≤ (1 / 2) ^ N := pow_le_pow_left₀ (pow_nonneg h0 m) hm N

/-- A union bound over at most `2^a` events of probability at most `(1/2)^N` each costs `a` bits:
`k · y ≤ (1/2)^(N - a)` for `0 ≤ k ≤ 2^a` and `0 ≤ y ≤ (1/2)^N`, when `a ≤ N`. -/
theorem mul_half_pow_le {k y : ℚ} {a N : ℕ} (hk : k ≤ 2 ^ a) (hy0 : 0 ≤ y)
    (hy : y ≤ (1 / 2) ^ N) (haN : a ≤ N) : k * y ≤ (1 / 2) ^ (N - a) := by
  have hsplit : ((1 : ℚ) / 2) ^ N = (1 / 2) ^ (N - a) * (1 / 2) ^ a := by
    rw [← pow_add, Nat.sub_add_cancel haN]
  have hone : (2 : ℚ) ^ a * (1 / 2) ^ a = 1 := by
    rw [← mul_pow]
    norm_num
  calc k * y ≤ 2 ^ a * (1 / 2) ^ N := mul_le_mul hk hy hy0 (by positivity)
    _ = (1 / 2) ^ (N - a) * (2 ^ a * (1 / 2) ^ a) := by rw [hsplit]; ring
    _ = (1 / 2) ^ (N - a) := by rw [hone, mul_one]

/-! ## The one-time counter search -/

/-- The number of digit hashes that WOTS+C rejects, `2^160 - |S_{53,8,232}|`. -/
def otsMissCount : ℕ := 1461148670713565371325190568204860557788684285760

/-- The probability that one counter of a one-time search is rejected is
`otsMissCount / 2^160`. -/
theorem one_sub_acceptProb_bonsai : 1 - acceptProb 53 8 232 = (otsMissCount : ℚ) / 2 ^ 160 := by
  rw [acceptProb_bonsai, otsMissCount]
  norm_num

/-- The rejection probability of one counter lies in `[0, 1]`. -/
theorem one_sub_acceptProb_bonsai_mem :
    0 ≤ 1 - acceptProb 53 8 232 ∧ 1 - acceptProb 53 8 232 ≤ 1 := by
  rw [acceptProb_bonsai]
  constructor <;> norm_num

/-- `otsMissCount^2870 · 2 ≤ (2^160)^2870`, by kernel evaluation on numbers of 459,200 bits. -/
theorem otsMissCount_pow : otsMissCount ^ 2870 * 2 ≤ (2 ^ 160) ^ 2870 := by
  decide +kernel

/-- 2870 counters of a one-time search are all rejected with probability at most `1/2`. -/
theorem otsMiss_pow_le_half : (1 - acceptProb 53 8 232) ^ 2870 ≤ 1 / 2 := by
  rw [one_sub_acceptProb_bonsai, div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast otsMissCount_pow

/-- The exponent of the exhaustion bound of a one-time counter search, `⌊2^32 / 2870⌋`. -/
def otsExhaustionBits : ℕ := 1496504

/-- **PROB2, arithmetic for a one-time counter search.** All `2^32` counters are rejected with
probability at most `2^(-1496504)`. -/
theorem otsMiss_pow_le : (1 - acceptProb 53 8 232) ^ 2 ^ 32 ≤ (1 / 2) ^ otsExhaustionBits :=
  pow_le_half_pow one_sub_acceptProb_bonsai_mem.1 one_sub_acceptProb_bonsai_mem.2
    otsMiss_pow_le_half (by norm_num [otsExhaustionBits])

/-- **A union over one-time counter searches.** A union over at most `2^a` one-time counter
searches is exhausted somewhere with probability at most `2^(-(1496504 - a))`. With `a = 33` this
covers all one-time keys of the hypertree, of which there are fewer than `2^33`
(`Roadmap.Counts.bonsai_wots_lt`). -/
theorem ots_union_le {k : ℚ} {a : ℕ} (hk : k ≤ 2 ^ a) (ha : a ≤ otsExhaustionBits) :
    k * (1 - acceptProb 53 8 232) ^ 2 ^ 32 ≤ (1 / 2) ^ (otsExhaustionBits - a) :=
  mul_half_pow_le hk (pow_nonneg one_sub_acceptProb_bonsai_mem.1 _) otsMiss_pow_le ha

/-! ## The randomizer search of a regular key -/

/-- 355 randomizer candidates of a regular key are all rejected with probability at most
`1/2`. -/
theorem randomizerMiss_pow_le_half : (1 - 1 / 2 ^ 9 : ℚ) ^ 355 ≤ 1 / 2 := by
  have h : (511 : ℕ) ^ 355 * 2 ≤ 512 ^ 355 := by decide +kernel
  rw [show (1 - 1 / 2 ^ 9 : ℚ) = 511 / 512 by norm_num, div_pow,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

/-- The exponent of the exhaustion bound of a randomizer search, `⌊2^32 / 355⌋`. -/
def randomizerExhaustionBits : ℕ := 12098499

/-- **PROB2, arithmetic for the randomizer search of a regular key.** All `2^32` candidates are
rejected with probability at most `2^(-12098499)`. -/
theorem randomizerMiss_pow_le :
    (1 - 1 / 2 ^ 9 : ℚ) ^ 2 ^ 32 ≤ (1 / 2) ^ randomizerExhaustionBits :=
  pow_le_half_pow (by norm_num) (by norm_num) randomizerMiss_pow_le_half
    (by norm_num [randomizerExhaustionBits])

/-- A union over at most `2^a` randomizer searches, for `a ≤ 12098499`. -/
theorem randomizer_union_le {k : ℚ} {a : ℕ} (hk : k ≤ 2 ^ a) (ha : a ≤ randomizerExhaustionBits) :
    k * (1 - 1 / 2 ^ 9 : ℚ) ^ 2 ^ 32 ≤ (1 / 2) ^ (randomizerExhaustionBits - a) :=
  mul_half_pow_le hk (pow_nonneg (by norm_num) _) randomizerMiss_pow_le ha

/-! ## The constants of the direct finish -/

section Direct

open ENNReal NNReal

/-- Division by a power of two commutes with the coercion from `ℝ≥0` to `ℝ≥0∞`. -/
theorem coe_div_two_pow (x : ℝ≥0) (k : ℕ) :
    ((x / 2 ^ k : ℝ≥0) : ℝ≥0∞) = (x : ℝ≥0∞) / 2 ^ k := by
  rw [ENNReal.coe_div (by positivity), ENNReal.coe_pow, ENNReal.coe_ofNat]

/-- **The linear terms of the custody bound.** Three units of `q / 2^160` (the collisions of F, H
and T, the digit hash, and the hidden inputs) with the term `q / 2^320` of the hidden inputs, and
the linear terms `17/8 · q / 2^160 + q / 2^320` of FORS coverage, sum to `c · q / 2^160` with
`c = 41/8 + 2 / 2^160`. -/
theorem custody_linear_eq (q : ℝ≥0∞) :
    3 * q / 2 ^ 160 + q / 2 ^ 320 + (17 / 8 * q / 2 ^ 160 + q / 2 ^ 320) =
      ((41 / 8 + 2 / 2 ^ 160 : ℝ≥0) : ℝ≥0∞) * q / 2 ^ 160 := by
  have h41 : ((41 / 8 : ℝ≥0) : ℝ≥0∞) = 3 + 17 / 8 := by
    rw [show (41 / 8 : ℝ≥0) = 3 + 17 / 8 by norm_num, ENNReal.coe_add,
      ENNReal.coe_div (by norm_num)]
    rfl
  have h320 : ((2 : ℝ≥0∞) ^ 320)⁻¹ = (2 ^ 160)⁻¹ * (2 ^ 160)⁻¹ := by
    rw [ENNReal.inv_pow, ENNReal.inv_pow, ← pow_add]
  rw [ENNReal.coe_add, coe_div_two_pow, ENNReal.coe_ofNat, h41]
  simp only [div_eq_mul_inv, h320]
  ring

set_option exponentiation.threshold 513 in
/-- **The lower-order terms of the custody bound.** For `q ≤ 2^160` hash queries and
`qs ≤ 2^28` signing queries, the exhaustion terms `2 / 2^E`, with `E ≥ 200`, and the two terms of
the first digest stage are together at most `2^(-160)`. -/
theorem custody_eta_le {q qs E : ℕ} (hq : q ≤ 2 ^ 160) (hqs : qs ≤ 2 ^ 28) (hE : 200 ≤ E) :
    2 / 2 ^ E + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 ≤
      (1 / 2 ^ 160 : ℝ≥0∞) := by
  have h1 : q * qs ≤ 2 ^ 188 := (Nat.mul_le_mul hq hqs).trans_eq (by norm_num)
  have h2 : (q + qs) ^ 2 ≤ 2 ^ 322 :=
    (Nat.pow_le_pow_left (Nat.add_le_add hq hqs) 2).trans (by norm_num)
  have key : 2 / 2 ^ 200 + ((2 ^ 188 : ℕ) : ℝ≥0) / 2 ^ 512 + ((2 ^ 322 : ℕ) : ℝ≥0) / 2 ^ 513 ≤
      1 / 2 ^ 160 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  have key' := ENNReal.coe_le_coe.2 key
  rw [ENNReal.coe_add, ENNReal.coe_add, coe_div_two_pow, coe_div_two_pow, coe_div_two_pow,
    coe_div_two_pow, ENNReal.coe_one, ENNReal.coe_ofNat, ENNReal.coe_natCast,
    ENNReal.coe_natCast] at key'
  exact (add_le_add (add_le_add (ENNReal.div_le_div_left (pow_le_pow_right₀ one_le_two hE) 2)
    (ENNReal.div_le_div_right (Nat.cast_le.2 h1) _))
    (ENNReal.div_le_div_right (Nat.cast_le.2 h2) _)).trans key'

/-- **The linear terms of the regular bound.** The three units of `q / 2^160` and the term
`q / 2^320` of `custody_linear_eq`, one unit for the preimage of a derived sibling, and the linear
terms `45/16 · q / 2^160 + q / 2^320` of FORS coverage, sum to `c · q / 2^160` with
`c = 109/16 + 2 / 2^160`. -/
theorem regular_linear_eq (q : ℝ≥0∞) :
    3 * q / 2 ^ 160 + q / 2 ^ 320 + q / 2 ^ 160 + (45 / 16 * q / 2 ^ 160 + q / 2 ^ 320) =
      ((109 / 16 + 2 / 2 ^ 160 : ℝ≥0) : ℝ≥0∞) * q / 2 ^ 160 := by
  have h109 : ((109 / 16 : ℝ≥0) : ℝ≥0∞) = 4 + 45 / 16 := by
    rw [show (109 / 16 : ℝ≥0) = 4 + 45 / 16 by norm_num, ENNReal.coe_add,
      ENNReal.coe_div (by norm_num)]
    rfl
  have h320 : ((2 : ℝ≥0∞) ^ 320)⁻¹ = (2 ^ 160)⁻¹ * (2 ^ 160)⁻¹ := by
    rw [ENNReal.inv_pow, ENNReal.inv_pow, ← pow_add]
  rw [ENNReal.coe_add, coe_div_two_pow, ENNReal.coe_ofNat, h109]
  simp only [div_eq_mul_inv, h320]
  ring

/-- **The lower-order terms of the regular bound.** The exhaustion terms `2 / 2^E`, with
`E ≥ 200`, and a term of at most `2^(-189)` (the first digest stage,
`ROM.Coverage.regularCoverEta_le`) are together at most `2^(-160)`. -/
theorem regular_eta_le {E : ℕ} {t : ℝ≥0∞} (hE : 200 ≤ E) (ht : t ≤ 1 / 2 ^ 189) :
    2 / 2 ^ E + t ≤ 1 / 2 ^ 160 := by
  have key : 2 / 2 ^ 200 + 1 / 2 ^ 189 ≤ (1 / 2 ^ 160 : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  have key' := ENNReal.coe_le_coe.2 key
  rw [ENNReal.coe_add, coe_div_two_pow, coe_div_two_pow, coe_div_two_pow, ENNReal.coe_one,
    ENNReal.coe_ofNat] at key'
  exact (add_le_add (ENNReal.div_le_div_left (pow_le_pow_right₀ one_le_two hE) 2) ht).trans key'

end Direct

end Numerics.Num3
