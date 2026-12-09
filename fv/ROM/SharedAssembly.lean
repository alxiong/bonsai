import ROM.Assembly
import ROM.SharedBudget

/-!
# The assembly of the shared-budget finish

The security statements of custody and regular keys with the events that are hits of a value
fixed before the adversary runs bounded on one query budget (`ROM/SharedBudget.lean`). No
statement is open.

Plan: `fv/plans/proof-shared-budget.md` (what is proven); `fv/plans/proof-direct.md` (the
assembly of the direct finish); `fv/plans/lemmas.md` (NUM3).

- `ROM.Coverage.prEvent_body_rest_le`: the events of a covered digest of a custody key other than
  the query keyed by SK.prf and the guessed randomizer.
- `ROM.sharedBound_custody`: for a custody key the advantage is at most
  `3 · q / 2^160 + q / 2^163 + 2 · q / 2^320 + 2 / 2^1496310 + q · qs / 2^512 + (q + qs)² / 2^513`.
  The three units are the target hits with the guessed randomizers
  (`ROM.prEvent_targetWin_or_guess_le`), the hidden inputs (`ROM.prEvent_hiddenWin_le`) and the
  query keyed by SK.prf (`ROM.prEvent_prfQueried_le`); `q / 2^163` is the covered digests.
- `ROM.sharedBound_regular`: for a regular key the advantage is at most
  `2 · q / 2^160 + q / 2^320 + 2 / 2^1496310` plus the coverage bound of regular keys
  (`ROM.coverageBound_regular`). The two units are the target hits, which include the preimage
  of a derived sibling (`ROM.prEvent_targetWin_le`), and the hidden inputs.
- `ROM.custodyBoundShared` (NUM3): `Statements.CustodyBound c 0 η` with `c = 25/8 + 2 / 2^160`.
- `ROM.regularBoundShared` (NUM3): `Statements.RegularBound c 0 η` with `c = 77/16 + 2 / 2^160`.

The lower-order terms `η` are those of the direct finish (`ROM/Assembly.lean`). The release
theorems `custody_release_shared` and `regular_release_shared` (`Audit.lean`) are the last two,
with the exponent written out.
-/

open OracleComp ENNReal NNReal

namespace ROM

open Surface Surface.Spec Surface.Oracle Surface.Games Bonsai

/-! ## The events of a covered digest that keep their own budget (custody keys) -/

namespace Coverage

open Numerics.Num2 Bonsai.Coverage

attribute [local irreducible] allPositions

variable {A : Adversary} {q qs : ℕ}

/-- **The three events of a covered digest that keep their own budget.** For an adversary of cost
at most `q` with at most `qs ≤ 2^28` signing queries, after the sampling of `K` and `S`: the
probability that a digest of the adversary is covered by at most `qs` digests of the signing
oracle, or a first-stage digest was guessed, or two first-stage digests collide. This is
`ROM.Coverage.prEvent_body_events_le` without the guessed randomizers. -/
theorem prEvent_body_rest_le (hA : A.QueryBound q qs) (hqs : qs ≤ 2 ^ 28)
    (K : Vector UInt8 40) (S : Node) :
    Pr{let z ← (simulateQ (ownedRomImpl Owner hashSpec)
        (directBody .custody A K S)).run OwnedCache.empty}[
        CovHit S qs z.2 ∨ PairHit (linkP S) (hitP S) z.2 ∨ PairHit (linkC S) hitC z.2] ≤
      q / 2 ^ 163 + ((qs * q : ℕ) / 2 ^ 512 + ((q + qs) ^ 2 : ℕ) / 2 ^ 513) := by
  have hq := isQueryBoundP_instrumentedBody hA .custody directPre (fun _ => pure ()) K S
  have hfacts : ∀ z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (directBody .custody A K S)).run OwnedCache.empty),
      Sound z.2 ∧ SignInv z.1.sk (z.1.signed.map (·.1)) z.2 ∧
        (∀ o p, (o, p) ∈ z.2.log → o.honest = true → isMsgPoint z.1.sk.S p = true →
          o = Owner.sign) ∧
        z.1.sk.S = S ∧ (z.1.signed.map (·.1)).length ≤ qs ∧ otherCount Owner.honest z.2 ≤ q := by
    intro z hz
    obtain ⟨hzD, hS⟩ := mem_support_run_instrumented_of_body hz
    obtain ⟨hs, hinv, hF⟩ := run_facts (A := A) hzD
    refine ⟨hs, hinv, hF, (sk_S_mode_of_mem_support hzD).1.trans hS, ?_, ?_⟩
    · rw [List.length_map]
      exact signed_length_le_of_mem_support_instrumented hA
        (mem_support_of_mem_support_simulateQ_run _ _ _ hzD)
    · simpa [otherCount, OwnedCache.empty] using
        otherCount_le_of_mem_support_run Owner.honest hq OwnedCache.empty hz
  -- a digest of the adversary is covered
  have h1 := prEvent_coveredHit_le (honest := Owner.honest) (cls := isRole S .D)
    (tg := digestTag) (draw := digestDraw) (covered := Covered) covered_cons
    (digestTag_law S) _ hq qs
  have h1' : (q : ℝ≥0∞) * avgCov digestDraw Covered qs [] ≤ q / 2 ^ 163 :=
    (mul_le_mul_right (avgCov_digestDraw_le Bonsai.prEvent_digestSig_eq hqs) _).trans
      (mul_one_div _ _).le
  -- a first-stage digest is guessed
  have h3 := prEvent_pairHit_le (link := linkP S) (hit := hitP S) (ε := 1 / 2 ^ 512)
    (hitP_le S) _ (N := qs * q) fun z hz => by
      obtain ⟨hs, hinv, hF, rfl, hlen, hq'⟩ := hfacts z hz
      exact (pairCount_linkP_le hs hinv hF).trans (Nat.mul_le_mul hlen hq')
  rw [mul_one_div] at h3
  -- two first-stage digests collide
  have h4 := prEvent_pairHit_le (link := linkC S) (hit := hitC) (ε := 1 / 2 ^ 512)
    (hitC_le S) _ (N := (q + qs) ^ 2 / 2) fun z hz => by
      obtain ⟨hs, hinv, hF, rfl, hlen, hq'⟩ := hfacts z hz
      exact (pairCount_linkC_le hs hinv hF).trans
        (Nat.div_le_div_right (Nat.pow_le_pow_left (Nat.add_le_add hq' hlen) 2))
  have h4' := h4.trans (natCast_half_mul_le _)
  refine (prEvent_or_le _ _ _).trans (add_le_add (h1.trans h1') ?_)
  exact (prEvent_or_le _ _ _).trans (add_le_add h3 h4')

end Coverage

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
of cost at most `q` with at most `qs ≤ 2^21` signing queries, the EU-CMA advantage is at most
`2 · q / 2^160 + q / 2^320 + 2 / 2^1496310` plus the coverage bound of regular keys. The events
of a win are grouped into four: the target hits, the hidden inputs, an exhausted search and a
covered digest. -/
theorem sharedBound_regular (hs : SignerHyp .regular qs) (hA : A.QueryBound q qs) :
    advantage .regular A ≤ q / 2 ^ 160 + (q / 2 ^ 160 + q / 2 ^ 320 + 1 / 2 ^ exhaustionBits) +
      1 / 2 ^ exhaustionBits + Coverage.regularCoverBound q qs := by
  rw [advantage_eq_prEvent_instrumented .regular A directPre fun _ => pure ()]
  change Pr{let z ← directRun .regular A}[z.1.wins = true] ≤ _
  refine (prEvent_mono_of_support _ _ _ fun z hz hwin => ?_).trans
    ((prEvent_or_le _ _ _).trans (add_le_add ((prEvent_or_le _ _ _).trans (add_le_add
      ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_targetWin_le hA)
        (prEvent_hiddenWin_le hA .regular)))
      (prEvent_residualWin_searchExhausted_le .regular A)))
      (coverageBound_regular A q qs hs hA)))
  rcases win_cases hz hwin with h | h | h | h | h | h
  · exact .inl (.inl (.inl (.inl h)))
  · exact .inl (.inl (.inl (.inr (.inl h))))
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)
  · exact .inl (.inl (.inl (.inr (.inr h))))
  · exact .inr h

end Bounds

/-! ## The constants (NUM3) -/

section Constants

/-- **The linear terms of the custody bound of the shared-budget finish.** Three units of
`q / 2^160` (the target hits with the guessed randomizers, the hidden inputs, the query keyed by
SK.prf), `q / 2^163` for the covered digests and two terms `q / 2^320` sum to `c · q / 2^160`
with `c = 25/8 + 2 / 2^160`. -/
theorem shared_custody_linear_eq (q : ℝ≥0∞) :
    3 * q / 2 ^ 160 + q / 2 ^ 163 + (q / 2 ^ 320 + q / 2 ^ 320) =
      ((25 / 8 + 2 / 2 ^ 160 : ℝ≥0) : ℝ≥0∞) * q / 2 ^ 160 := by
  have h25 : ((25 / 8 : ℝ≥0) : ℝ≥0∞) = 3 + 1 / 8 := by
    rw [show (25 / 8 : ℝ≥0) = 3 + 1 / 8 by norm_num, ENNReal.coe_add,
      ENNReal.coe_div (by norm_num)]
    rfl
  have h320 : ((2 : ℝ≥0∞) ^ 320)⁻¹ = (2 ^ 160)⁻¹ * (2 ^ 160)⁻¹ := by
    rw [ENNReal.inv_pow, ENNReal.inv_pow, ← pow_add]
  have h163 : ((2 : ℝ≥0∞) ^ 163)⁻¹ = (2 ^ 160)⁻¹ * 8⁻¹ := by
    have hp : (2 : ℝ≥0∞) ^ 163 = 2 ^ 160 * 8 := by
      rw [show (163 : ℕ) = 160 + 3 from rfl, pow_add]
      congr 1
      norm_num
    rw [hp, ENNReal.mul_inv (by simp) (by simp)]
  rw [ENNReal.coe_add, Numerics.Num3.coe_div_two_pow, ENNReal.coe_ofNat, h25]
  simp only [div_eq_mul_inv, h320, h163]
  ring

/-- **The linear terms of the regular bound of the shared-budget finish.** Two units of
`q / 2^160` (the target hits, the hidden inputs) with the term `q / 2^320` of the hidden inputs,
and the linear terms `45/16 · q / 2^160 + q / 2^320` of FORS coverage, sum to `c · q / 2^160` with
`c = 77/16 + 2 / 2^160`. -/
theorem shared_regular_linear_eq (q : ℝ≥0∞) :
    2 * q / 2 ^ 160 + q / 2 ^ 320 + (45 / 16 * q / 2 ^ 160 + q / 2 ^ 320) =
      ((77 / 16 + 2 / 2 ^ 160 : ℝ≥0) : ℝ≥0∞) * q / 2 ^ 160 := by
  have h77 : ((77 / 16 : ℝ≥0) : ℝ≥0∞) = 2 + 45 / 16 := by
    rw [show (77 / 16 : ℝ≥0) = 2 + 45 / 16 by norm_num, ENNReal.coe_add,
      ENNReal.coe_div (by norm_num)]
    rfl
  have h320 : ((2 : ℝ≥0∞) ^ 320)⁻¹ = (2 ^ 160)⁻¹ * (2 ^ 160)⁻¹ := by
    rw [ENNReal.inv_pow, ENNReal.inv_pow, ← pow_add]
  rw [ENNReal.coe_add, Numerics.Num3.coe_div_two_pow, ENNReal.coe_ofNat, h77]
  simp only [div_eq_mul_inv, h320]
  ring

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
  rw [ENNReal.coe_zero, add_zero, ← shared_custody_linear_eq, Nat.mul_comm qs q]
  simp only [div_eq_mul_inv]
  ring

/-- **NUM3, regular keys, shared-budget finish.** The regular statement holds with
`c = 77/16 + 2 / 2^160`, `c₀ = 0` and the lower-order term
`2 / 2^1496310 + (q + 2^32 qs)² / 2^512 + (q + 2^32 qs)² / 2^513`.

In `c`, `77/16` is 1 for the collisions of F, H and T, the digit-hash collision and the preimage
of a derived sibling together, 1 for the hidden inputs and `45/16` for FORS coverage. The hidden
inputs and FORS coverage have one term `q / 2^320` each, which counts `2^-160`. -/
@[roadmap "NUM3"]
theorem regularBoundShared : Statements.RegularBound (77 / 16 + 2 / 2 ^ 160) 0 fun q qs =>
    2 / 2 ^ exhaustionBits + ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 512 +
      ((q + qs * 2 ^ 32) ^ 2 : ℕ) / 2 ^ 513 := by
  refine ⟨fun A q qs hs hA => ?_, fun q qs hq hs => ?_⟩
  · refine (sharedBound_regular hs hA).trans (le_of_eq ?_)
    beta_reduce
    rw [ENNReal.coe_zero, add_zero, ← shared_regular_linear_eq,
      Coverage.regularCoverBound, Coverage.regularCoverEta]
    simp only [div_eq_mul_inv]
    ring
  · beta_reduce
    rw [add_assoc]
    exact Numerics.Num3.regular_eta_le le_exhaustionBits (Coverage.regularCoverEta_le hq hs.budget)

end Constants

end ROM
