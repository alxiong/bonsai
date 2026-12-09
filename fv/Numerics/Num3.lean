import Numerics.Num1
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# NUM3

The constants c, c0 and η of each finish, for both modes.

Plan: `fv/plans/lemmas.md` (concrete bounds).

## The exhaustion part of η (PROB2)

This file has, so far, the arithmetic of the exhausted counter searches
(`fv/plans/lemmas.md`, PROB2; `fv/plans/assumptions.md`, exhaustion semantics). A search tries
`2^32` counters, and each counter is accepted with probability `p`. The probability that all fail
is `(1 - p)^(2^32)`.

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

end Numerics.Num3
