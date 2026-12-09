import ROM.Assembly
import ROM.SharedBudget
import ROM.SharedRegular

/-!
# The assembly of the shared-budget finish

The security statements of custody and regular keys with the events that are hits of a value
fixed before the adversary runs bounded on one query budget (`ROM/SharedBudget.lean`). No
statement is open.

Plan: `fv/plans/proof-shared-budget.md` (what is proven); `fv/plans/proof-direct.md` (the
assembly of the direct finish); `fv/plans/lemmas.md` (NUM3).

- `ROM.sharedBound_custody`: for a custody key the advantage is at most
  `3 · q / 2^160 + q / 2^163 + 2 · q / 2^320 + 2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`.
  The three units are the target hits with the guessed randomizers
  (`ROM.prEvent_targetWin_or_guess_le`), the hidden inputs (`ROM.prEvent_hiddenWin_le`) and the
  query keyed by SK.prf (`ROM.prEvent_prfQueried_le`); `q / 2^163` is the covered digests.
- `ROM.sharedBound_regular`: for a regular key and `q + 2^32 < 2^160` the advantage is at most
  `q / (2^160 - (q + 2^32)) + 2 · q / 2^160 + q / 2^162 + 2 · q / 2^320 + 2 / 2^1496310` plus the
  two 512-bit terms. The first term is the target hits, which include the preimage of a derived
  sibling, with the accepted randomizers (`ROM.prEvent_targetWin_or_badAt_le`); the two units are
  the hidden inputs and the query keyed by SK.prf; `q / 2^162` is the covered digests.
- `ROM.custodyBoundShared` (NUM3): `Statements.CustodyBound c 0 η` with `c = 25/8 + 2 / 2^160`.
- `ROM.regularBoundShared` (NUM3): `Statements.RegularBound c 0 η` with `c = 59/16 + 2 / 2^160`.
  The first term is at most `23/16 · q / 2^160` wherever the bound is below 1
  (`ROM.guessBound_le_23`).

The lower-order terms `η` are those of the direct finish (`ROM/Assembly.lean`). The arithmetic of
the constants is in `Numerics/Num3.lean` (`Numerics.Num3.shared_custody_linear_eq`,
`Numerics.Num3.shared_regular_linear_eq`, `Numerics.Num3.div_le_mul_div_23`). The release
theorems `custody_release_shared` and `regular_release_shared` (`Audit.lean`) are the last two,
with the exponent written out.
-/

open OracleComp ENNReal NNReal

namespace ROM

open Surface Surface.Spec Surface.Oracle Surface.Games Bonsai

attribute [local irreducible] allPositions

/-! ## The bounds -/

section Bounds

variable {A : Adversary} {q qs : ℕ}

/-- **The bound of the shared-budget finish, custody keys.** For a custody key and an adversary
of cost at most `q` with at most `qs ≤ 2^28` signing queries, the EU-CMA advantage is at most
`3 · q / 2^160 + q / 2^163 + 2 · q / 2^320 + 2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`.
The events of a win are grouped into five: the target hits with the guessed randomizers, the
hidden inputs, an exhausted search, a query keyed by SK.prf, and the other events of a covered
digest. -/
theorem sharedBound_custody (hs : SignerHyp .custody qs) (hA : A.QueryBound q qs) :
    advantage .custody A ≤ q / 2 ^ 160 + (q / 2 ^ 160 + q / 2 ^ 320 + 1 / 2 ^ exhaustionBits) +
      1 / 2 ^ exhaustionBits + (q / 2 ^ 160 + q / 2 ^ 320) +
      (q / 2 ^ 163 + ((qs * q : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513)) := by
  have hqs : qs ≤ 2 ^ 28 := hs.budget
  -- the five bounds, on the run with a query log
  have hJ := prEvent_targetWin_or_guess_le hA
  have hH := prEvent_hiddenWin_le hA .custody
  have hX := prEvent_residualWin_searchExhausted_le .custody A
  have hC := prEvent_prfQueried_le hA .custody
  have hR : Pr{let z ← directRun .custody A}[
      Coverage.CovHit z.1.S qs z.2 ∨ PairHit (Coverage.linkP z.1.S) (Coverage.hitP z.1.S) z.2 ∨
        PairHit (Coverage.linkC z.1.S) Coverage.hitC z.2] ≤
      q / 2 ^ 163 + ((qs * q : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513) :=
    prEvent_directRun_le_of_body
      (P := fun S z => Coverage.CovHit S qs z.2 ∨ PairHit (Coverage.linkP S) (Coverage.hitP S) z.2 ∨
        PairHit (Coverage.linkC S) Coverage.hitC z.2)
      fun K S => Coverage.prEvent_body_rest_le hA hqs K S
  rw [prEvent_directRun_eq] at hJ hH hX hR
  rw [advantage_eq_prEvent_instrumented .custody A directPre fun _ => pure ()]
  change Pr{let z ← directRun .custody A}[z.1.wins = true] ≤ _
  rw [prEvent_directRun_eq]
  refine (prEvent_mono_of_support _ _ _ fun z hz hwin => ?_).trans
    ((prEvent_or_le _ _ _).trans (add_le_add ((prEvent_or_le _ _ _).trans (add_le_add
      ((prEvent_or_le _ _ _).trans (add_le_add ((prEvent_or_le _ _ _).trans
        (add_le_add hJ hH)) hX)) hC)) hR))
  have hzD := mem_support_directRun_of_directRunQ hz
  rcases win_cases hzD hwin with h | h | h | h | h | h
  · exact .inl (.inl (.inl (.inl (.inl (.inl h)))))
  · exact .inl (.inl (.inl (.inl (.inl (.inr (.inl h))))))
  · exact .inl (.inl (.inl (.inr h)))
  · exact .inl (.inl (.inr h))
  · exact .inl (.inl (.inl (.inl (.inl (.inr (.inr h))))))
  · rcases Coverage.events_of_coveredWin hA hz h with h | h | h | h | h
    · exact .inl (.inr h)
    · exact .inr (.inl h)
    · exact .inl (.inl (.inl (.inl (.inr h))))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

/-- **The bound of the shared-budget finish, regular keys.** For a regular key and an adversary
of cost at most `q`, with `q + 2^32 < 2^160`, with at most `qs ≤ 2^21` signing queries, the
EU-CMA advantage is at most
`q / (2^160 - (q + 2^32)) + 2 · q / 2^160 + q / 2^162 + 2 · q / 2^320 + 2 / 2^1496310` plus the
two 512-bit terms. The events of a win are grouped into five: the target hits with the accepted
randomizers, the hidden inputs, an exhausted search, a query keyed by SK.prf, and the other
events of a covered digest. -/
theorem sharedBound_regular (hs : SignerHyp .regular qs) (hA : A.QueryBound q qs)
    (hlt : q + 2 ^ 32 < 2 ^ 160) :
    advantage .regular A ≤ Coverage.guessBound q +
      (q / 2 ^ 160 + q / 2 ^ 320 + 1 / 2 ^ exhaustionBits) + 1 / 2 ^ exhaustionBits +
      (q / 2 ^ 160 + q / 2 ^ 320) + (q / 2 ^ 162 + Coverage.regularCoverEta q qs) := by
  have hqs : qs ≤ 2 ^ 21 := hs.budget
  have hJ := prEvent_targetWin_or_badAt_le hA hlt
  have hH := prEvent_hiddenWin_le hA .regular
  have hX := prEvent_residualWin_searchExhausted_le .regular A
  have hC := prEvent_prfQueried_le hA .regular
  have hR : Pr{let z ← directRun .regular A}[
      ((Coverage.liveHist z.1.S z.2).length ≤ qs ∧
        ∃ a ∈ otherTags Owner.honest (Coverage.isRole z.1.S .D) Coverage.digestTag z.2,
          Numerics.Num2.Covered (Coverage.liveHist z.1.S z.2) a) ∨
      PairHit (Coverage.linkID z.1.S) (Coverage.hitP z.1.S) z.2 ∨
        PairHit (Coverage.linkC z.1.S) Coverage.hitC z.2] ≤
      q / 2 ^ 162 + Coverage.regularCoverEta q qs :=
    prEvent_directRun_le_of_body
      (P := fun S z => ((Coverage.liveHist S z.2).length ≤ qs ∧
        ∃ a ∈ otherTags Owner.honest (Coverage.isRole S .D) Coverage.digestTag z.2,
          Numerics.Num2.Covered (Coverage.liveHist S z.2) a) ∨
        PairHit (Coverage.linkID S) (Coverage.hitP S) z.2 ∨
          PairHit (Coverage.linkC S) Coverage.hitC z.2)
      fun K S => Coverage.prEvent_regular_body_le hA hqs K S
  rw [prEvent_directRun_eq] at hJ hH hX hR
  rw [advantage_eq_prEvent_instrumented .regular A directPre fun _ => pure ()]
  change Pr{let z ← directRun .regular A}[z.1.wins = true] ≤ _
  rw [prEvent_directRun_eq]
  refine (prEvent_mono_of_support _ _ _ fun z hz hwin => ?_).trans
    ((prEvent_or_le _ _ _).trans (add_le_add ((prEvent_or_le _ _ _).trans (add_le_add
      ((prEvent_or_le _ _ _).trans (add_le_add ((prEvent_or_le _ _ _).trans
        (add_le_add hJ hH)) hX)) hC)) hR))
  have hzD := mem_support_directRun_of_directRunQ hz
  have hS : z.1.sk.S = z.1.S := (sk_S_mode_of_mem_support hzD).1
  dsimp only
  rw [← hS]
  rcases win_cases hzD hwin with h | h | h | h | h | h
  · exact .inl (.inl (.inl (.inl (.inl (.inl h)))))
  · exact .inl (.inl (.inl (.inl (.inl (.inr (.inl h))))))
  · exact .inl (.inl (.inl (.inr h)))
  · exact .inl (.inl (.inr h))
  · exact .inl (.inl (.inl (.inl (.inl (.inr (.inr h))))))
  · rcases Coverage.regular_events_of_coveredWin hA hzD h with (⟨o, input, hm, ho⟩ | hd) | hb | hc
    · exact .inl (.inr ⟨input, Coverage.mem_qlog_of_other _ hz _ hm ho⟩)
    · exact .inr (.inr hd)
    · exact .inl (.inl (.inl (.inl (.inr hb))))
    · exact .inr (.inl hc)

end Bounds

/-! ## The constants (NUM3) -/

section Constants

/-- **The target hits with the accepted randomizers of a regular key.** The ratio
`q / (2^160 - (q + 2^32))` is at most `23/16 · q / 2^160` as long as `59/16 · q / 2^160 < 1`. -/
theorem guessBound_le_23 {q : ℕ} (hq : 59 * q < 16 * 2 ^ 160) :
    Coverage.guessBound q ≤ 23 / 16 * q / 2 ^ 160 := by
  have h := Numerics.Num3.div_le_mul_div_23 (q := q) (m := 2 ^ 160 - (q + 2 ^ 32))
    (N := 2 ^ 160) (by omega) (by norm_num) (by omega)
  have e : ((2 ^ 160 : ℕ) : ℝ≥0∞) = 2 ^ 160 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [e] at h
  exact h

/-- The linear bound of a regular key is at least 1 once `59 · q ≥ 16 · 2^160`. -/
theorem one_le_shared_regular {q : ℕ} (hq : ¬ 59 * q < 16 * 2 ^ 160) :
    (1 : ℝ≥0∞) ≤ ((59 / 16 + 2 / 2 ^ 160 : ℝ≥0) : ℝ≥0∞) * q / 2 ^ 160 := by
  have hn : ((16 * 2 ^ 160 : ℕ) : ℝ≥0∞) ≤ ((59 * q : ℕ) : ℝ≥0∞) :=
    Nat.cast_le.mpr (Nat.le_of_not_lt hq)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
    Nat.cast_ofNat] at hn
  have h1 : (1 : ℝ≥0∞) ≤ 59 / 16 * q / 2 ^ 160 := by
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul, div_eq_mul_inv, mul_right_comm,
      ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
    exact hn
  have h59 : (59 : ℝ≥0∞) / 16 = ((59 / 16 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]
    rfl
  refine h1.trans ?_
  rw [h59, ENNReal.coe_add]
  exact ENNReal.div_le_div_right (mul_le_mul_left le_self_add _) _

/-- **NUM3, custody keys, shared-budget finish.** The custody statement holds with
`c = 25/8 + 2 / 2^160`, `c₀ = 0` and the lower-order term
`2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`.

In `c`, `25/8` is 1 for the collisions of F, H and T, the digit-hash collision and the guessed
randomizers together, 1 for the hidden inputs, 1 for the query keyed by SK.prf and `1/8` for the
covered digests. The hidden inputs and the query keyed by SK.prf have one term `q / 2^320` each,
which counts `2^-160`. -/
@[roadmap "NUM3"]
theorem custodyBoundShared : Statements.CustodyBound (25 / 8 + 2 / 2 ^ 160) 0 fun q qs =>
    2 / 2 ^ exhaustionBits + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 := by
  refine ⟨fun A q qs hs hA => ?_, fun q qs hq hs =>
    Numerics.Num3.custody_eta_le hq hs.budget le_exhaustionBits⟩
  refine (sharedBound_custody hs hA).trans (le_of_eq ?_)
  beta_reduce
  rw [ENNReal.coe_zero, add_zero, ← Numerics.Num3.shared_custody_linear_eq, Nat.mul_comm qs q]
  simp only [div_eq_mul_inv]
  ring

/-- **NUM3, regular keys, shared-budget finish.** The regular statement holds with
`c = 59/16 + 2 / 2^160`, `c₀ = 0` and the lower-order term
`2 / 2^1496310 + (q + 2^32 qs)² / 2^512 + (q + 2^32 qs)² / 2^513`.

In `c`, `59/16` is `23/16` for the collisions of F, H and T, the digit-hash collision, the
preimage of a derived sibling and the accepted randomizers together, 1 for the hidden inputs, 1
for the query keyed by SK.prf and `1/4` for the covered digests. The hidden inputs and the query
keyed by SK.prf have one term `q / 2^320` each, which counts `2^-160`. The constant `23/16` bounds
`2^160 / (2^160 - (q + 2^32))` as long as `59 · q < 16 · 2^160`; beyond that the bound is at
least 1. -/
@[roadmap "NUM3"]
theorem regularBoundShared : Statements.RegularBound (59 / 16 + 2 / 2 ^ 160) 0 fun q qs =>
    2 / 2 ^ exhaustionBits + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
      ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513 := by
  refine ⟨fun A q qs hs hA => ?_, fun q qs hq hs => ?_⟩
  · beta_reduce
    rw [ENNReal.coe_zero, add_zero]
    by_cases hq : 59 * q < 16 * 2 ^ 160
    · refine (sharedBound_regular hs hA (by omega)).trans ?_
      refine (add_le_add (add_le_add (add_le_add (add_le_add (guessBound_le_23 hq) le_rfl)
        le_rfl) le_rfl) le_rfl).trans (le_of_eq ?_)
      rw [← Numerics.Num3.shared_regular_linear_eq, Coverage.regularCoverEta]
      simp only [div_eq_mul_inv]
      ring
    · rw [advantage_eq_prEvent_instrumented .regular A directPre fun _ => pure ()]
      exact (prEvent_le_one _).trans ((one_le_shared_regular hq).trans le_self_add)
  · beta_reduce
    rw [add_assoc]
    exact Numerics.Num3.regular_eta_le le_exhaustionBits (Coverage.regularCoverEta_le hq hs.budget)

end Constants

end ROM
