import Surface.Compression
import ROM.SharedPrfAssembly
import ROM.B6CDigit

/-!
# B6-C: the transfer

The release bounds of the idealized model carry over to the compression experiment
(`Surface/Compression.lean`) with the losses of the simulation added to the lower-order term `η`.

Plan: `fv/plans/stretch-b6.md` (the transfer).

- `Simulation mode loss`: every compression adversary of cost `q` with `qs` signing queries has
  an adversary of the idealized model with the same resources whose advantage is at least the
  compression advantage minus `loss q qs`.
- `boundC_of_simulation`: a bound of the idealized model and a simulation with loss `loss` give
  the bound of the compression model with `η + loss` and the same constants `c`, `c₀`.
- `lossC`: the loss of the simulator of `fv/plans/stretch-b6.md`. The term
  `C(N_S + 1, 2) / 2^256` is the probability that the presampled chaining values of BLAKE2s (the
  seed block of S and the `N_S` first blocks of G) are not distinct, about `2^-161`; the term
  `(q_b² + 2 q_b) / 2^512` is the BLAKE2b term for `q_b = q + 2^96 qs + 2^64` compressions (the
  adversary and the verification, at most `2^96` per signing query, at most `2^64` in key
  generation).
- `custody_eta_lossC_le`, `regular_eta_lossC_le`: the lower-order terms of the two best release
  theorems plus `lossC` are at most `2^-160` (`Statements.LowerOrder`).
- `custodyBoundC_of_simulation`, `regularBoundC_of_simulation`: the release statements of the
  compression model at the constants of `custody_release_shared_prf` and
  `regular_release_shared_prf`, from `Simulation`.
-/

open OracleSpec OracleComp ENNReal NNReal

namespace ROM.B6C

open Surface Surface.Spec

/-! ## The simulation statement -/

/-- **Simulation.** For every compression adversary `A` of cost `q` that makes `qs` signing
queries within the budget, there is an adversary `A'` of the idealized model, of cost `q` with
`qs` signing queries, whose advantage is at least that of `A` minus `loss q qs`. -/
def Simulation (mode : Mode) (loss : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (A : Compression.Adversary) (q qs : ℕ), qs ≤ signingBudget mode → A.QueryBound q qs →
    ∃ A' : Games.Adversary, A'.QueryBound q qs ∧
      Compression.advantage mode A ≤ Games.advantage mode A' + loss q qs

/-- **The transfer.** A bound of the idealized model and a simulation with loss `loss` give the
bound of the compression model with the same constants and the loss added to `η`. -/
theorem boundC_of_simulation {mode : Mode} {c c₀ : ℝ≥0∞} {η loss : ℕ → ℕ → ℝ≥0∞}
    (hB : Statements.Bound mode c c₀ η) (hS : Simulation mode loss) :
    Compression.BoundC mode c c₀ fun q qs => η q qs + loss q qs := by
  intro A q qs hs hA
  obtain ⟨A', hA', hadv⟩ := hS A q qs hs hA
  calc Compression.advantage mode A ≤ Games.advantage mode A' + loss q qs := hadv
    _ ≤ c * (q + c₀) / 2 ^ Statements.securityBits + η q qs + loss q qs := by
        gcongr
        exact hB A' q qs hs hA'
    _ = c * (q + c₀) / 2 ^ Statements.securityBits + (η q qs + loss q qs) := add_assoc _ _ _

/-! ## The losses -/

/-- The BLAKE2b compressions of a run of the compression experiment: at most `q` of the adversary
and the verification of its output, `2^96` per signing query and `2^64` in key generation. -/
def blake2bBudget (q qs : ℕ) : ℕ := q + qs * 2 ^ 96 + 2 ^ 64

/-- The loss of the simulator: the presampled chaining values of BLAKE2s are not distinct, or
the chains of BLAKE2b are not followed (`fv/plans/stretch-b6.md`). -/
noncomputable def lossC (q qs : ℕ) : ℝ≥0∞ :=
  ((B6C.digitBlockCount + 1).choose 2 : ℕ) / 2 ^ 256 +
    (blake2bBudget q qs ^ 2 + 2 * blake2bBudget q qs : ℕ) / 2 ^ 512

/-- `C(N_S + 1, 2) ≤ 2^95 + 2^89`. -/
theorem choose_digitBlockCount_succ_le : (B6C.digitBlockCount + 1).choose 2 ≤ 2 ^ 95 + 2 ^ 89 := by
  rw [Nat.choose_two_right]
  norm_num [B6C.digitBlockCount]

set_option exponentiation.threshold 600 in
/-- `q_b² + 2 q_b ≤ 2^323` for `q ≤ 2^160` and `qs ≤ 2^28`. -/
theorem blake2bBudget_sq_le {q qs : ℕ} (hq : q ≤ 2 ^ 160) (hqs : qs ≤ 2 ^ 28) :
    blake2bBudget q qs ^ 2 + 2 * blake2bBudget q qs ≤ 2 ^ 323 := by
  have hb : blake2bBudget q qs ≤ 2 ^ 161 := by
    unfold blake2bBudget
    have : qs * 2 ^ 96 ≤ 2 ^ 28 * 2 ^ 96 := Nat.mul_le_mul_right _ hqs
    have h2 : (2 : ℕ) ^ 160 + 2 ^ 28 * 2 ^ 96 + 2 ^ 64 ≤ 2 ^ 161 := by norm_num
    omega
  calc blake2bBudget q qs ^ 2 + 2 * blake2bBudget q qs ≤ (2 ^ 161) ^ 2 + 2 * 2 ^ 161 := by
        gcongr
    _ ≤ 2 ^ 323 := by norm_num

set_option exponentiation.threshold 600 in
/-- `lossC q qs ≤ (2^95 + 2^89) / 2^256 + 2^323 / 2^512`. -/
theorem lossC_le {q qs : ℕ} (hq : q ≤ 2 ^ 160) (hqs : qs ≤ 2 ^ 28) :
    lossC q qs ≤ ((2 ^ 95 + 2 ^ 89 : ℕ) : ℝ≥0∞) / 2 ^ 256 + ((2 ^ 323 : ℕ) : ℝ≥0∞) / 2 ^ 512 :=
  add_le_add (ENNReal.div_le_div_right (Nat.cast_le.2 choose_digitBlockCount_succ_le) _)
    (ENNReal.div_le_div_right (Nat.cast_le.2 (blake2bBudget_sq_le hq hqs)) _)

set_option exponentiation.threshold 600 in
/-- **The lower-order terms of the custody bound with the losses.** For `q ≤ 2^160` and
`qs ≤ 2^28`, the lower-order term of `custody_release_shared_prf` plus `lossC` is at most
`2^-160`. -/
theorem custody_eta_lossC_le {q qs E : ℕ} (hq : q ≤ 2 ^ 160) (hqs : qs ≤ 2 ^ 28) (hE : 200 ≤ E) :
    2 / 2 ^ E + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 + lossC q qs ≤
      (1 / 2 ^ 160 : ℝ≥0∞) := by
  have h1 : q * qs ≤ 2 ^ 188 := (Nat.mul_le_mul hq hqs).trans_eq (by norm_num)
  have h2 : (q + qs) ^ 2 ≤ 2 ^ 322 :=
    (Nat.pow_le_pow_left (Nat.add_le_add hq hqs) 2).trans (by norm_num)
  have key : 2 / 2 ^ 200 + ((2 ^ 188 : ℕ) : ℝ≥0) / 2 ^ 512 + ((2 ^ 322 : ℕ) : ℝ≥0) / 2 ^ 513 +
      (((2 ^ 95 + 2 ^ 89 : ℕ) : ℝ≥0) / 2 ^ 256 + ((2 ^ 323 : ℕ) : ℝ≥0) / 2 ^ 512) ≤
      1 / 2 ^ 160 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  have key' := ENNReal.coe_le_coe.2 key
  rw [ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_add,
    Numerics.Num3.coe_div_two_pow, Numerics.Num3.coe_div_two_pow, Numerics.Num3.coe_div_two_pow,
    Numerics.Num3.coe_div_two_pow, Numerics.Num3.coe_div_two_pow, Numerics.Num3.coe_div_two_pow,
    ENNReal.coe_one, ENNReal.coe_ofNat, ENNReal.coe_natCast, ENNReal.coe_natCast,
    ENNReal.coe_natCast, ENNReal.coe_natCast] at key'
  exact (add_le_add (add_le_add (add_le_add
    (ENNReal.div_le_div_left (pow_le_pow_right₀ one_le_two hE) 2)
    (ENNReal.div_le_div_right (Nat.cast_le.2 h1) _))
    (ENNReal.div_le_div_right (Nat.cast_le.2 h2) _)) (lossC_le hq (hqs.trans le_rfl))).trans key'

set_option exponentiation.threshold 600 in
/-- **The lower-order terms of the regular bound with the losses.** For `q ≤ 2^160` and
`qs ≤ 2^21`, the lower-order term of `regular_release_shared_prf` plus `lossC` is at most
`2^-160`. -/
theorem regular_eta_lossC_le {q qs E : ℕ} {t : ℝ≥0∞} (hq : q ≤ 2 ^ 160) (hqs : qs ≤ 2 ^ 21)
    (hE : 200 ≤ E) (ht : t ≤ 1 / 2 ^ 189) :
    2 / 2 ^ E + t + lossC q qs ≤ (1 / 2 ^ 160 : ℝ≥0∞) := by
  have key : 2 / 2 ^ 200 + 1 / 2 ^ 189 +
      (((2 ^ 95 + 2 ^ 89 : ℕ) : ℝ≥0) / 2 ^ 256 + ((2 ^ 323 : ℕ) : ℝ≥0) / 2 ^ 512) ≤
      (1 / 2 ^ 160 : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  have key' := ENNReal.coe_le_coe.2 key
  rw [ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_add,
    Numerics.Num3.coe_div_two_pow, Numerics.Num3.coe_div_two_pow, Numerics.Num3.coe_div_two_pow,
    Numerics.Num3.coe_div_two_pow, Numerics.Num3.coe_div_two_pow, ENNReal.coe_one,
    ENNReal.coe_ofNat, ENNReal.coe_natCast, ENNReal.coe_natCast] at key'
  exact (add_le_add (add_le_add (ENNReal.div_le_div_left (pow_le_pow_right₀ one_le_two hE) 2) ht)
    (lossC_le hq (hqs.trans (by norm_num)))).trans key'

/-! ## The release statements of the compression model -/

/-- **Custody keys in the compression model**, from a simulation with loss `lossC`: the statement
of `custody_release_shared_prf` with `lossC` added to `η`. -/
theorem custodyBoundC_of_simulation (hS : Simulation .custody lossC) :
    Compression.CustodyBoundC (17 / 8 + 2 / 2 ^ 160) 0 fun q qs =>
      2 / 2 ^ exhaustionBits + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 +
        lossC q qs :=
  ⟨boundC_of_simulation custodyBoundPrf.1 hS, fun _ _ hq hs =>
    custody_eta_lossC_le hq hs le_exhaustionBits⟩

/-- **Regular keys in the compression model**, from a simulation with loss `lossC`: the statement
of `regular_release_shared_prf` with `lossC` added to `η`. -/
theorem regularBoundC_of_simulation (hS : Simulation .regular lossC) :
    Compression.RegularBoundC (45 / 16 + 2 / 2 ^ 160) 0 fun q qs =>
      2 / 2 ^ exhaustionBits + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
        ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513 + lossC q qs :=
  ⟨boundC_of_simulation regularBoundPrf.1 hS, fun _ _ hq hs => by
    beta_reduce
    rw [add_assoc (2 / 2 ^ exhaustionBits)]
    exact regular_eta_lossC_le hq hs le_exhaustionBits
      (Coverage.regularCoverEta_le hq hs)⟩

end ROM.B6C
