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

- `ROM.Coverage.prEvent_body_rest_le`: the events of a covered digest of a custody key other than
  the query keyed by SK.prf and the guessed randomizer.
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

The lower-order terms `η` are those of the direct finish (`ROM/Assembly.lean`). The release
theorems `custody_release_shared` and `regular_release_shared` (`Audit.lean`) are the last two,
with the exponent written out.
-/

open OracleComp ENNReal NNReal

namespace ROM

open Surface Surface.Spec Surface.Oracle Surface.Games Bonsai

attribute [local irreducible] allPositions

/-! ## The events of a covered digest that keep their own budget (custody keys) -/

namespace Coverage

open Numerics.Num2 Bonsai.Coverage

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

/-- `59/16` is `23/16` for the target hits with the accepted randomizers, 2 for the hidden inputs
and the query keyed by SK.prf, and `1/4` for the covered digests. -/
theorem fiftyNine_sixteenths : ((59 / 16 : ℝ≥0) : ℝ≥0∞) = 23 / 16 + 2 + 1 / 4 := by
  rw [show (59 / 16 : ℝ≥0) = 23 / 16 + 2 + 1 / 4 by norm_num, ENNReal.coe_add,
    ENNReal.coe_add, ENNReal.coe_div (by norm_num), ENNReal.coe_div (by norm_num)]
  rfl

/-- **The linear terms of the regular bound of the shared-budget finish.** The term
`23/16 · q / 2^160` of the target hits with the accepted randomizers, two units of `q / 2^160`
(the hidden inputs, the query keyed by SK.prf), `q / 2^162` for the covered digests and two terms
`q / 2^320` sum to `c · q / 2^160` with `c = 59/16 + 2 / 2^160`. -/
theorem shared_regular_linear_eq (q : ℝ≥0∞) :
    23 / 16 * q / 2 ^ 160 + 2 * q / 2 ^ 160 + q / 2 ^ 162 + (q / 2 ^ 320 + q / 2 ^ 320) =
      ((59 / 16 + 2 / 2 ^ 160 : ℝ≥0) : ℝ≥0∞) * q / 2 ^ 160 := by
  have h320 : ((2 : ℝ≥0∞) ^ 320)⁻¹ = (2 ^ 160)⁻¹ * (2 ^ 160)⁻¹ := by
    rw [ENNReal.inv_pow, ENNReal.inv_pow, ← pow_add]
  have h162 : ((2 : ℝ≥0∞) ^ 162)⁻¹ = (2 ^ 160)⁻¹ * 4⁻¹ := by
    have hp : (2 : ℝ≥0∞) ^ 162 = 2 ^ 160 * 4 := by
      rw [show (162 : ℕ) = 160 + 2 from rfl, pow_add]
      congr 1
      norm_num
    rw [hp, ENNReal.mul_inv (by simp) (by simp)]
  rw [ENNReal.coe_add, Numerics.Num3.coe_div_two_pow, ENNReal.coe_ofNat, fiftyNine_sixteenths]
  simp only [div_eq_mul_inv, h320, h162]
  ring

/-- A ratio of natural numbers is at most `23/16` times another with the same numerator. This is
`Numerics.Num3.div_le_mul_div` with `23` in place of `25`. -/
theorem div_le_mul_div_23 {q m N : ℕ} (hm : m ≠ 0) (hN : N ≠ 0) (h : 16 * N ≤ 23 * m) :
    (q : ℝ≥0∞) / m ≤ 23 / 16 * q / N := by
  have hmE : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hNE : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hinv : (m : ℝ≥0∞)⁻¹ ≤ 23 / 16 * (N : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_le_iff_le_mul (fun _ => hmE) (fun h => absurd h (ENNReal.natCast_ne_top m))]
    have h' : (16 : ℝ≥0∞) * N ≤ 23 * m := by exact_mod_cast h
    calc (1 : ℝ≥0∞) = (16 * N) * ((16 : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹) := by
          rw [mul_mul_mul_comm, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
            ENNReal.mul_inv_cancel hNE (ENNReal.natCast_ne_top N), one_mul]
      _ ≤ (23 * m) * ((16 : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞)⁻¹) := mul_le_mul_left h' _
      _ = _ := by rw [div_eq_mul_inv]; ring
  calc (q : ℝ≥0∞) / m = q * (m : ℝ≥0∞)⁻¹ := div_eq_mul_inv _ _
    _ ≤ q * (23 / 16 * (N : ℝ≥0∞)⁻¹) := mul_le_mul_right hinv _
    _ = _ := by rw [div_eq_mul_inv _ (N : ℝ≥0∞)]; ring

/-- **The target hits with the accepted randomizers of a regular key.** The ratio
`q / (2^160 - (q + 2^32))` is at most `23/16 · q / 2^160` as long as `59/16 · q / 2^160 < 1`. -/
theorem guessBound_le_23 {q : ℕ} (hq : 59 * q < 16 * 2 ^ 160) :
    Coverage.guessBound q ≤ 23 / 16 * q / 2 ^ 160 := by
  have h := div_le_mul_div_23 (q := q) (m := 2 ^ 160 - (q + 2 ^ 32)) (N := 2 ^ 160) (by omega)
    (by norm_num) (by omega)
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
  rw [ENNReal.coe_zero, add_zero, ← shared_custody_linear_eq, Nat.mul_comm qs q]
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
      rw [← shared_regular_linear_eq, Coverage.regularCoverEta]
      simp only [div_eq_mul_inv]
      ring
    · rw [advantage_eq_prEvent_instrumented .regular A directPre fun _ => pure ()]
      exact (prEvent_le_one _).trans ((one_le_shared_regular hq).trans le_self_add)
  · beta_reduce
    rw [add_assoc]
    exact Numerics.Num3.regular_eta_le le_exhaustionBits (Coverage.regularCoverEta_le hq hs.budget)

end Constants

end ROM
