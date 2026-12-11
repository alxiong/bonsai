import ROM.SharedAssembly
import ROM.SharedPrf

/-!
# The assembly with the query keyed by SK.prf on the shared budget

The security statements of custody and regular keys with the query keyed by SK.prf charged to the
query budget of the target hits (`ROM/SharedPrf.lean`). No statement is open.

Plan: `fv/plans/proof-shared-budget.md` (what is proven; the query keyed by SK.prf);
`fv/plans/lemmas.md` (NUM3).

- `ROM.prfBound_custody`: for a custody key the advantage is at most
  `2 · q / 2^160 + q / 2^163 + 2 · q / 2^320 + 2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`.
  The two units are the target hits with the guessed randomizers and the query keyed by SK.prf
  (`ROM.prEvent_targetWin_or_guess_or_prf_le`), and the hidden inputs
  (`ROM.prEvent_hiddenWin_le`); `q / 2^163` is the covered digests.
- `ROM.prfBound_regular`: for a regular key and `q + 2^32 < 2^160` the advantage is at most
  `q / (2^160 - (q + 2^32)) + q / 2^160 + q / 2^162 + 2 · q / 2^320 + 2 / 2^1496310` plus the two
  512-bit terms. The first term is the target hits with the accepted randomizers and the query
  keyed by SK.prf (`ROM.prEvent_targetWin_or_badAt_or_prf_le`).
- `ROM.custodyBoundPrf` (NUM3): `Statements.CustodyBound c 0 η` with `c = 17/8 + 2 / 2^160`.
- `ROM.regularBoundPrf` (NUM3): `Statements.RegularBound c 0 η` with `c = 45/16 + 2 / 2^160`.
  The first term is at most `25/16 · q / 2^160` wherever the bound is below 1
  (`Numerics.Num3.guess_le`).

The lower-order terms `η` are those of the direct finish (`ROM/Assembly.lean`). The arithmetic of
the constants is in `Numerics/Num3.lean` (`Numerics.Num3.prf_custody_linear_eq`,
`Numerics.Num3.prf_regular_linear_eq`). The release theorems `custody_release_shared_prf` and
`regular_release_shared_prf` (`Audit.lean`) are the last two, with the exponent written out.
-/

open OracleComp ENNReal NNReal

namespace ROM

open Surface Surface.Spec Surface.Oracle Surface.Games Bonsai

attribute [local irreducible] allPositions

/-! ## The bounds -/

section Bounds

variable {A : Adversary} {q qs : ℕ}

/-- **The bound with the query keyed by SK.prf on the shared budget, custody keys.** For a custody
key and an adversary of cost at most `q` with at most `qs ≤ 2^28` signing queries, the EU-CMA
advantage is at most
`2 · q / 2^160 + q / 2^163 + 2 · q / 2^320 + 2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`.
The events of a win are grouped into four: the target hits with the guessed randomizers and the
query keyed by SK.prf, the hidden inputs, an exhausted search, and the other events of a covered
digest. -/
theorem prfBound_custody (hs : qs ≤ signingBudget .custody) (hA : A.QueryBound q qs) :
    advantage .custody A ≤ (q / 2 ^ 160 + q / 2 ^ 320) +
      (q / 2 ^ 160 + q / 2 ^ 320 + 1 / 2 ^ exhaustionBits) + 1 / 2 ^ exhaustionBits +
      (q / 2 ^ 163 + ((qs * q : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513)) := by
  have hqs : qs ≤ 2 ^ 28 := hs
  -- the four bounds, on the run with a query log
  have hJ := prEvent_targetWin_or_guess_or_prf_le hA
  have hH := prEvent_hiddenWin_le hA .custody
  have hX := prEvent_residualWin_searchExhausted_le .custody A
  have hR : Pr{let z ← directRun .custody A}[
      Coverage.CovHit z.1.S qs z.2 ∨ PairHit (Coverage.linkP z.1.S) (Coverage.hitP z.1.S) z.2 ∨
        PairHit (Coverage.linkC z.1.S) Coverage.hitC z.2] ≤
      q / 2 ^ 163 + ((qs * q : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513) :=
    prEvent_directRun_le_of_body
      (P := fun S z => Coverage.CovHit S qs z.2 ∨ PairHit (Coverage.linkP S) (Coverage.hitP S) z.2 ∨
        PairHit (Coverage.linkC S) Coverage.hitC z.2)
      fun K S => Coverage.prEvent_body_rest_le hA hqs K S
  rw [prEvent_directRun_eq] at hH hX hR
  rw [advantage_eq_prEvent_instrumented .custody A directPre fun _ => pure ()]
  change Pr{let z ← directRun .custody A}[z.1.wins = true] ≤ _
  rw [prEvent_directRun_eq]
  refine (prEvent_mono_of_support _ _ _ fun z hz hwin => ?_).trans
    ((prEvent_or_le _ _ _).trans (add_le_add ((prEvent_or_le _ _ _).trans (add_le_add
      ((prEvent_or_le _ _ _).trans (add_le_add hJ hH)) hX)) hR))
  have hzD := mem_support_directRun_of_directRunQ hz
  rcases win_cases hzD hwin with h | h | h | h | h | h
  · exact .inl (.inl (.inl (.inl (.inl (.inl h)))))
  · exact .inl (.inl (.inl (.inl (.inl (.inr (.inl h))))))
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)
  · exact .inl (.inl (.inl (.inl (.inl (.inr (.inr h))))))
  · rcases Coverage.events_of_coveredWin hA hz h with h | h | h | h | h
    · exact .inl (.inl (.inl (.inr h)))
    · exact .inr (.inl h)
    · exact .inl (.inl (.inl (.inl (.inr h))))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

/-- **The bound with the query keyed by SK.prf on the shared budget, regular keys.** For a regular
key and an adversary of cost at most `q`, with `q + 2^32 < 2^160`, with at most `qs ≤ 2^21`
signing queries, the EU-CMA advantage is at most
`q / (2^160 - (q + 2^32)) + q / 2^160 + q / 2^162 + 2 · q / 2^320 + 2 / 2^1496310` plus the two
512-bit terms. The events of a win are grouped into four: the target hits with the accepted
randomizers and the query keyed by SK.prf, the hidden inputs, an exhausted search, and the other
events of a covered digest. -/
theorem prfBound_regular (hs : qs ≤ signingBudget .regular) (hA : A.QueryBound q qs)
    (hlt : q + 2 ^ 32 < 2 ^ 160) :
    advantage .regular A ≤ (Coverage.guessBound q + q / 2 ^ 320) +
      (q / 2 ^ 160 + q / 2 ^ 320 + 1 / 2 ^ exhaustionBits) + 1 / 2 ^ exhaustionBits +
      (q / 2 ^ 162 + Coverage.regularCoverEta q qs) := by
  have hqs : qs ≤ 2 ^ 21 := hs
  have hJ := prEvent_targetWin_or_badAt_or_prf_le hA hlt
  have hH := prEvent_hiddenWin_le hA .regular
  have hX := prEvent_residualWin_searchExhausted_le .regular A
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
  rw [prEvent_directRun_eq] at hH hX hR
  rw [advantage_eq_prEvent_instrumented .regular A directPre fun _ => pure ()]
  change Pr{let z ← directRun .regular A}[z.1.wins = true] ≤ _
  rw [prEvent_directRun_eq]
  refine (prEvent_mono_of_support _ _ _ fun z hz hwin => ?_).trans
    ((prEvent_or_le _ _ _).trans (add_le_add ((prEvent_or_le _ _ _).trans (add_le_add
      ((prEvent_or_le _ _ _).trans (add_le_add hJ hH)) hX)) hR))
  have hzD := mem_support_directRun_of_directRunQ hz
  have hS : z.1.sk.S = z.1.S := (sk_S_mode_of_mem_support hzD).1
  dsimp only
  rw [← hS]
  rcases win_cases hzD hwin with h | h | h | h | h | h
  · exact .inl (.inl (.inl (.inl (.inl (.inl h)))))
  · exact .inl (.inl (.inl (.inl (.inl (.inr (.inl h))))))
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)
  · exact .inl (.inl (.inl (.inl (.inl (.inr (.inr h))))))
  · rcases Coverage.regular_events_of_coveredWin hA hzD h with (⟨o, input, hm, ho⟩ | hd) | hb | hc
    · exact .inl (.inl (.inl (.inr ⟨input, Coverage.mem_qlog_of_other _ hz _ hm ho⟩)))
    · exact .inr (.inr hd)
    · exact .inl (.inl (.inl (.inl (.inr hb))))
    · exact .inr (.inl hc)

end Bounds

/-! ## The constants (NUM3) -/

section Constants

/-- **NUM3, custody keys, with the query keyed by SK.prf on the shared budget.** The custody
statement holds with `c = 17/8 + 2 / 2^160`, `c₀ = 0` and the lower-order term
`2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`.

In `c`, `17/8` is 1 for the collisions of F, H and T, the digit-hash collision, the guessed
randomizers and the query keyed by SK.prf together, 1 for the hidden inputs and `1/8` for the
covered digests. The hop for `K` has one term `q / 2^320` in the first class and one in the
hidden inputs; each counts `2^-160`. -/
@[roadmap "NUM3"]
theorem custodyBoundPrf : Statements.CustodyBound (17 / 8 + 2 / 2 ^ 160) 0 fun q qs =>
    2 / 2 ^ exhaustionBits + (q * qs : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513 := by
  refine ⟨fun A q qs hs hA => ?_, fun q qs hq hs =>
    Numerics.Num3.custody_eta_le hq hs le_exhaustionBits⟩
  refine (prfBound_custody hs hA).trans (le_of_eq ?_)
  beta_reduce
  rw [securityBits_eq, ENNReal.coe_zero, add_zero, ← Numerics.Num3.prf_custody_linear_eq, Nat.mul_comm qs q]
  simp only [div_eq_mul_inv]
  ring

/-- **NUM3, regular keys, with the query keyed by SK.prf on the shared budget.** The regular
statement holds with `c = 45/16 + 2 / 2^160`, `c₀ = 0` and the lower-order term
`2 / 2^1496310 + (q + 2^32 qs)² / 2^512 + (q + 2^32 qs)² / 2^513`.

In `c`, `45/16` is `25/16` for the collisions of F, H and T, the digit-hash collision, the
preimage of a derived sibling, the accepted randomizers and the query keyed by SK.prf together, 1
for the hidden inputs and `1/4` for the covered digests. The hop for `K` has one term `q / 2^320`
in the first class and one in the hidden inputs; each counts `2^-160`. The constant `25/16`
bounds `2^160 / (2^160 - (q + 2^32))` as long as `45 · q < 16 · 2^160`; beyond that the bound is
at least 1. -/
@[roadmap "NUM3"]
theorem regularBoundPrf : Statements.RegularBound (45 / 16 + 2 / 2 ^ 160) 0 fun q qs =>
    2 / 2 ^ exhaustionBits + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
      ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513 := by
  refine ⟨fun A q qs hs hA => ?_, fun q qs hq hs => ?_⟩
  · beta_reduce
    rw [securityBits_eq, ENNReal.coe_zero, add_zero]
    by_cases hq : 45 * q < 16 * 2 ^ 160
    · have hguess : Coverage.guessBound q ≤ 25 / 16 * q / 2 ^ 160 := Numerics.Num3.guess_le hq
      refine (prfBound_regular hs hA (by omega)).trans ?_
      refine (add_le_add (add_le_add (add_le_add (add_le_add hguess le_rfl) le_rfl) le_rfl)
        le_rfl).trans (le_of_eq ?_)
      rw [← Numerics.Num3.prf_regular_linear_eq, Coverage.regularCoverEta]
      simp only [div_eq_mul_inv]
      ring
    · have h1 := Numerics.Num3.one_le_coe_mul_div (c := 45) (q := q) (2 / 2 ^ 160)
        (Nat.le_of_not_lt hq)
      rw [Nat.cast_ofNat] at h1
      rw [advantage_eq_prEvent_instrumented .regular A directPre fun _ => pure ()]
      exact (prEvent_le_one _).trans (h1.trans le_self_add)
  · beta_reduce
    rw [add_assoc]
    exact Numerics.Num3.regular_eta_le le_exhaustionBits (Coverage.regularCoverEta_le hq hs)

end Constants

end ROM
