import ROM.CoverageIdeal
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Coverage by a history that keeps only some honest answers

The form of `ROM.prEvent_coveredHit_le` for regular keys (`fv/plans/proof-coverage.md`, B3 with
PROB1 and PROB3). A regular signer evaluates one digest after another and uses the first one with
a live position, so only the honest digests with a live position enter the history.

The setting is that of `ROM/CoverageLemma.lean`, with a predicate `keep` on tags. The history
`keptTags s` is the list of the tags that satisfy `keep`, at the class points with honest owners.
There are two laws: `drawC` is the law of the tag of a fresh answer, and `drawH` is the law of a
tag given that it satisfies `keep`. The candidates are all tags at class points with non-honest
owners, with no condition.

- `prEvent_keptHit_le`: the probability that, at the end, the history has at most `n` entries and
  covers a candidate is at most `q * avgCov₂ drawC drawH covered n []`, the coverage of the ideal
  experiment with `n` independent tags of law `drawH` and one candidate of law `drawC`. An honest
  answer whose tag is rejected leaves the history unchanged, so the number of honest queries does
  not enter.
- `avgCov₂_le_of_live`: for `drawC` uniform on the signatures of NUM2 and `drawH` uniform on the
  signatures at live positions, this coverage is at most `Numerics.Num2.avgCoveredFraction`.
-/

open OracleSpec OracleComp ENNReal

namespace ROM

/-! ## The ideal average with two laws -/

section Ideal

variable {S : Type} (drawC drawH : ProbComp S) (covered : List S → S → Prop)

/-- The probability that a candidate of law `drawC` is covered by the history `h` extended by `r`
independent draws of law `drawH`. -/
noncomputable def avgCov₂ (r : ℕ) (h : List S) : ℝ≥0∞ :=
  expDraw drawC fun a => covProb drawH covered r h a

variable {drawC drawH covered}

theorem avgCov₂_succ (r : ℕ) (h : List S) :
    avgCov₂ drawC drawH covered (r + 1) h =
      expDraw drawH fun b => avgCov₂ drawC drawH covered r (b :: h) := by
  simp only [avgCov₂, covProb_succ, expDraw, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => mul_left_comm _ _ _

/-- `drawH` is the law `drawC` conditioned on the tags that satisfy `keep`, which have total
probability `p` under `drawC`. -/
structure IsCond (drawC drawH : ProbComp S) (keep : S → Bool) (p : ℝ≥0∞) : Prop where
  kept : ∀ a, keep a = true → Pr{let b ← drawC}[b = a] = p * Pr{let b ← drawH}[b = a]
  other : ∀ a, keep a = false → Pr{let b ← drawH}[b = a] = 0

/-- Replacing a rejected tag by the average over the accepted ones gives that average. -/
theorem IsCond.expDraw_ite {keep : S → Bool} {p : ℝ≥0∞} (h : IsCond drawC drawH keep p)
    (φ : S → ℝ≥0∞) :
    expDraw drawC (fun a => if keep a then φ a else expDraw drawH φ) = expDraw drawH φ := by
  have hkeep : ∀ ψ : S → ℝ≥0∞, ∑' a, Pr{let b ← drawC}[b = a] * (if keep a then ψ a else 0) =
      p * expDraw drawH ψ := fun ψ => by
    rw [expDraw, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun a => ?_
    cases hk : keep a with
    | true => simp [h.kept a hk, mul_assoc]
    | false => simp [h.other a hk]
  have hone := hkeep fun _ => expDraw drawH φ
  rw [expDraw_const] at hone
  calc expDraw drawC (fun a => if keep a then φ a else expDraw drawH φ)
      = ∑' a, (Pr{let b ← drawC}[b = a] * (if keep a then φ a else 0) +
          Pr{let b ← drawC}[b = a] * (if keep a then 0 else expDraw drawH φ)) := by
        refine tsum_congr fun a => ?_
        cases hk : keep a <;> simp [hk]
    _ = ∑' a, (Pr{let b ← drawC}[b = a] * (if keep a then expDraw drawH φ else 0) +
          Pr{let b ← drawC}[b = a] * (if keep a then 0 else expDraw drawH φ)) := by
        rw [tsum_add, tsum_add, hkeep, hone]
    _ = expDraw drawC fun _ => expDraw drawH φ := by
        refine tsum_congr fun a => ?_
        cases keep a <;> simp
    _ = expDraw drawH φ := expDraw_const _

end Ideal

/-! ## The potential -/

section Potential

variable {ι Ω S : Type} {spec : OracleSpec ι} (honest : Ω → Bool) (cls : ι → Bool)
  (tg : (t : ι) → spec.Range t → S) (keep : S → Bool) (drawC drawH : ProbComp S)
  (covered : List S → S → Prop) (n : ℕ)

/-- The history of a state: the tags that satisfy `keep`, at the logged class points with an
honest owner, newest first. -/
def keptTags (s : OwnedCache Ω spec) : List S := (histTags honest cls tg s).filter keep

/-- The potential: the sum, over the candidates, of the probability that the history, extended to
`n` entries by independent draws of law `drawH`, covers the candidate. It is zero when the history
has more than `n` entries. -/
noncomputable def keptPot (s : OwnedCache Ω spec) : ℝ≥0∞ :=
  if (keptTags honest cls tg keep s).length ≤ n then
    ((otherTags honest cls tg s).map (covProb drawH covered
      (n - (keptTags honest cls tg keep s).length) (keptTags honest cls tg keep s))).sum
  else 0

/-- The expected increment of the potential at a fresh candidate. -/
noncomputable def keptRate (s : OwnedCache Ω spec) : ℝ≥0∞ :=
  if (keptTags honest cls tg keep s).length ≤ n then
    avgCov₂ drawC drawH covered (n - (keptTags honest cls tg keep s).length)
      (keptTags honest cls tg keep s)
  else 0

variable {honest cls tg keep drawC drawH covered n} [DecidableEq ι]

theorem keptTags_record {s : OwnedCache Ω spec} (hs : s.Logged) {o : Ω} {x : ι}
    (hx : s.cache x = none) (u : spec.Range x) :
    keptTags honest cls tg keep (s.record o x u) =
      (if honest o && cls x && keep (tg x u) then [tg x u] else []) ++
        keptTags honest cls tg keep s := by
  unfold keptTags
  rw [histTags_record hs hx, List.filter_append]
  cases honest o <;> cases cls x <;> cases hk : keep (tg x u) <;> simp [hk]

/-- Averaging over a draw of the history that the budget `n` may not allow. -/
theorem expDraw_budget_le {p : ℝ≥0∞} (hcond : IsCond drawC drawH keep p) (h : List S)
    (V : ℕ → List S → ℝ≥0∞) (hV : ∀ r h, V (r + 1) h = expDraw drawH fun b => V r (b :: h)) :
    (expDraw drawC fun a =>
      if keep a then (if h.length + 1 ≤ n then V (n - (h.length + 1)) (a :: h) else 0)
      else if h.length ≤ n then V (n - h.length) h else 0) ≤
      if h.length ≤ n then V (n - h.length) h else 0 := by
  by_cases h1 : h.length + 1 ≤ n
  · have h0 : h.length ≤ n := Nat.le_of_succ_le h1
    simp only [h1, h0, ↓reduceIte]
    rw [show n - h.length = n - (h.length + 1) + 1 by omega, hV]
    exact (hcond.expDraw_ite fun a => V (n - (h.length + 1)) (a :: h)).le
  · simp only [h1, ↓reduceIte]
    refine (expDraw_mono (ψ := fun _ => if h.length ≤ n then V (n - h.length) h else 0)
      fun a => ?_).trans (expDraw_const _).le
    cases keep a <;> simp

variable [∀ t, SampleableType (spec.Range t)]

/-- **One fresh sample.** The expected potential plus `m` times the rate grows by at most the rate
if the owner is not honest, and not at all otherwise. -/
theorem keptPot_record_le {p : ℝ≥0∞} (hcond : IsCond drawC drawH keep p)
    (htag : ∀ x, cls x = true → ∀ a : S,
      Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[tg x u = a] =
        Pr{let b ← drawC}[b = a])
    {s : OwnedCache Ω spec} (hs : s.Logged) {o : Ω} {x : ι} (hx : s.cache x = none) (m : ℕ) :
    ∑' u, Pr{let y ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[y = u] *
        (keptPot honest cls tg keep drawH covered n (s.record o x u) +
          m * keptRate honest cls tg keep drawC drawH covered n (s.record o x u)) ≤
      keptPot honest cls tg keep drawH covered n s +
        (m + if honest o then 0 else 1 : ℕ) *
          keptRate honest cls tg keep drawC drawH covered n s := by
  have hpull : ∀ g : spec.Range x → ℝ≥0∞,
      ∑' u, Pr{let y ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[y = u] * ((m : ℝ≥0∞) * g u) =
        m * ∑' u, Pr{let y ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[y = u] * g u :=
    fun g => by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun u => mul_left_comm _ _ _
  simp only [mul_add]
  rw [tsum_add, hpull]
  cases hcls : cls x with
  | false =>
    have h1 : ∀ u, keptPot honest cls tg keep drawH covered n (s.record o x u) =
        keptPot honest cls tg keep drawH covered n s := fun u => by
      simp only [keptPot, keptTags_record hs hx, otherTags_record hs hx, hcls, Bool.and_false,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    have h2 : ∀ u, keptRate honest cls tg keep drawC drawH covered n (s.record o x u) =
        keptRate honest cls tg keep drawC drawH covered n s := fun u => by
      simp only [keptRate, keptTags_record hs hx, hcls, Bool.and_false,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    simp only [h1, h2, tsum_uniform_mul_const]
    gcongr
    exact Nat.le_add_right _ _
  | true =>
    cases ho : honest o with
    | true =>
      simp only [↓reduceIte, add_zero]
      refine add_le_add ?_ (mul_le_mul_right ?_ _)
      · have h1 : ∀ u, keptPot honest cls tg keep drawH covered n (s.record o x u) =
            if keep (tg x u) then
              (if (keptTags honest cls tg keep s).length + 1 ≤ n then
                ((otherTags honest cls tg s).map (covProb drawH covered
                  (n - ((keptTags honest cls tg keep s).length + 1))
                  (tg x u :: keptTags honest cls tg keep s))).sum else 0)
            else keptPot honest cls tg keep drawH covered n s := fun u => by
          unfold keptPot
          rw [keptTags_record hs hx, otherTags_record hs hx]
          cases hk : keep (tg x u) <;> simp [ho, hcls]
        simp only [h1]
        rw [tsum_tag_eq_expDraw htag hcls (fun a => if keep a then
              (if (keptTags honest cls tg keep s).length + 1 ≤ n then
                ((otherTags honest cls tg s).map (covProb drawH covered
                  (n - ((keptTags honest cls tg keep s).length + 1))
                  (a :: keptTags honest cls tg keep s))).sum else 0)
            else keptPot honest cls tg keep drawH covered n s)]
        refine expDraw_budget_le hcond (keptTags honest cls tg keep s)
          (fun r h => ((otherTags honest cls tg s).map (covProb drawH covered r h)).sum)
          fun r h => ?_
        rw [expDraw, tsum_mul_list_sum]
        exact congrArg List.sum (List.map_congr_left fun a _ => covProb_succ r h a)
      · have h2 : ∀ u, keptRate honest cls tg keep drawC drawH covered n (s.record o x u) =
            if keep (tg x u) then
              (if (keptTags honest cls tg keep s).length + 1 ≤ n then
                avgCov₂ drawC drawH covered (n - ((keptTags honest cls tg keep s).length + 1))
                  (tg x u :: keptTags honest cls tg keep s) else 0)
            else keptRate honest cls tg keep drawC drawH covered n s := fun u => by
          unfold keptRate
          rw [keptTags_record hs hx]
          cases hk : keep (tg x u) <;> simp [ho, hcls]
        simp only [h2]
        rw [tsum_tag_eq_expDraw htag hcls (fun a => if keep a then
              (if (keptTags honest cls tg keep s).length + 1 ≤ n then
                avgCov₂ drawC drawH covered (n - ((keptTags honest cls tg keep s).length + 1))
                  (a :: keptTags honest cls tg keep s) else 0)
            else keptRate honest cls tg keep drawC drawH covered n s)]
        exact expDraw_budget_le hcond (keptTags honest cls tg keep s)
          (avgCov₂ drawC drawH covered) avgCov₂_succ
    | false =>
      have h1 : ∀ u, keptPot honest cls tg keep drawH covered n (s.record o x u) =
          (if (keptTags honest cls tg keep s).length ≤ n then
            covProb drawH covered (n - (keptTags honest cls tg keep s).length)
              (keptTags honest cls tg keep s) (tg x u) else 0) +
            keptPot honest cls tg keep drawH covered n s := fun u => by
        unfold keptPot
        rw [keptTags_record hs hx, otherTags_record hs hx]
        by_cases hc : (keptTags honest cls tg keep s).length ≤ n <;> simp [ho, hcls, hc]
      have h2 : ∀ u, keptRate honest cls tg keep drawC drawH covered n (s.record o x u) =
          keptRate honest cls tg keep drawC drawH covered n s := fun u => by
        unfold keptRate
        rw [keptTags_record hs hx]
        simp [ho]
      have h3 : ∑' u, Pr{let y ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[y = u] *
          (if (keptTags honest cls tg keep s).length ≤ n then
            covProb drawH covered (n - (keptTags honest cls tg keep s).length)
              (keptTags honest cls tg keep s) (tg x u) else 0) =
          keptRate honest cls tg keep drawC drawH covered n s := by
        unfold keptRate
        split
        · exact tsum_tag_eq_expDraw htag hcls (covProb drawH covered
            (n - (keptTags honest cls tg keep s).length) (keptTags honest cls tg keep s))
        · simp
      simp only [h1, h2, mul_add, tsum_uniform_mul_const]
      rw [tsum_add, h3, tsum_uniform_mul_const]
      simp only [Bool.false_eq_true, ↓reduceIte]
      push_cast
      rw [add_mul, one_mul]
      refine le_of_eq ?_
      ac_rfl

/-- **The expected final potential** is at most the initial potential plus `q` times the initial
rate. -/
theorem expected_keptPot_le {p : ℝ≥0∞} (hcond : IsCond drawC drawH keep p)
    (htag : ∀ x, cls x = true → ∀ a : S,
      Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[tg x u = a] =
        Pr{let b ← drawC}[b = a])
    {α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α) {q : ℕ}
    (hq : IsQueryBoundP oa (IsOtherQuery honest) q) (s : OwnedCache Ω spec) (hs : s.Logged) :
    ∑' z, Pr{let u ← (simulateQ (ownedRomImpl Ω spec) oa).run s}[u = z] *
        keptPot honest cls tg keep drawH covered n z.2 ≤
      keptPot honest cls tg keep drawH covered n s +
        q * keptRate honest cls tg keep drawC drawH covered n s := by
  induction oa using OracleComp.inductionOn generalizing q s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, tsum_prEvent_pure_mul]
    exact le_self_add
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    obtain ⟨hpos, hk⟩ := hq
    rw [simulateQ_query_bind, StateT.run_bind, tsum_prEvent_bind_mul]
    have hcont : ∑' z₁, Pr{let u ← (ownedRomImpl Ω spec t).run s}[u = z₁] *
        (∑' z, Pr{let u ← (simulateQ (ownedRomImpl Ω spec) (k z₁.1)).run z₁.2}[u = z] *
          keptPot honest cls tg keep drawH covered n z.2) ≤
        ∑' z₁, Pr{let u ← (ownedRomImpl Ω spec t).run s}[u = z₁] *
          (keptPot honest cls tg keep drawH covered n z₁.2 +
            (if IsOtherQuery honest t then q - 1 else q : ℕ) *
              keptRate honest cls tg keep drawC drawH covered n z₁.2) := by
      refine tsum_le_tsum fun z₁ => ?_
      by_cases hz : z₁ ∈ support ((ownedRomImpl Ω spec t).run s)
      · refine mul_le_mul_right (ih z₁.1 (hk z₁.1) z₁.2 ?_) _
        rcases step_cases t s hz with h | ⟨o, x, u, -, -, h⟩ <;> rw [h]
        exacts [hs, logged_record hs u]
      · simp [prEvent_eq_zero_of_not_mem_support _ hz]
    refine hcont.trans ?_
    have hsame : ∀ m : ℕ, m ≤ q → keptPot honest cls tg keep drawH covered n s +
          m * keptRate honest cls tg keep drawC drawH covered n s ≤
        keptPot honest cls tg keep drawH covered n s +
          q * keptRate honest cls tg keep drawC drawH covered n s := fun m hm => by gcongr
    have hle : (if IsOtherQuery honest t then q - 1 else q) ≤ q := by
      split
      · exact Nat.sub_le _ _
      · exact le_rfl
    rcases t with m | ⟨o, x⟩
    · rw [ownedRomImpl_run_inl, tsum_prEvent_map_mul]
      dsimp only
      rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
      exact hsame _ hle
    · cases hx : s.cache x with
      | some u =>
        rw [ownedRomImpl_run_of_some o hx, tsum_prEvent_pure_mul]
        exact hsame _ hle
      | none =>
        rw [ownedRomImpl_run_of_none o hx, tsum_prEvent_map_mul]
        refine (keptPot_record_le hcond htag hs hx _).trans (le_of_eq ?_)
        congr 3
        cases ho : honest o with
        | true => simp [IsOtherQuery, ho]
        | false =>
          have hq0 : 0 < q := hpos.resolve_left (by simp [IsOtherQuery, ho])
          simp only [IsOtherQuery, ho, ↓reduceIte, Bool.false_eq_true]
          omega

/-- **Coverage by a history that keeps only some honest answers.** Let the tag of a fresh answer
at every class point have the law `drawC`, let `drawH` be `drawC` conditioned on `keep`, and let
`covered` be monotone in the history. Run a computation that makes at most `q` hash queries with
non-honest owners, from the empty cache. The probability that, at the end, at most `n` class
points with honest owners have a tag that satisfies `keep`, and these tags cover the tag of some
class point with a non-honest owner, is at most `q * avgCov₂ drawC drawH covered n []`. -/
theorem prEvent_keptHit_le {p : ℝ≥0∞} (hcond : IsCond drawC drawH keep p)
    (hmono : ∀ h b a, covered h a → covered (b :: h) a)
    (htag : ∀ x, cls x = true → ∀ a : S,
      Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[tg x u = a] =
        Pr{let b ← drawC}[b = a])
    {α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α) {q : ℕ}
    (hq : IsQueryBoundP oa (IsOtherQuery honest) q) (n : ℕ) :
    Pr{let z ← (simulateQ (ownedRomImpl Ω spec) oa).run OwnedCache.empty}[
        (keptTags honest cls tg keep z.2).length ≤ n ∧
          ∃ a ∈ otherTags honest cls tg z.2, covered (keptTags honest cls tg keep z.2) a] ≤
      q * avgCov₂ drawC drawH covered n [] := by
  have hcost : ∀ z : α × OwnedCache Ω spec,
      ((keptTags honest cls tg keep z.2).length ≤ n ∧
        ∃ a ∈ otherTags honest cls tg z.2, covered (keptTags honest cls tg keep z.2) a) →
        1 ≤ keptPot honest cls tg keep drawH covered n z.2 := by
    rintro z ⟨hn, a, ha, hc⟩
    rw [keptPot, ite_eq_left hn]
    calc (1 : ℝ≥0∞) = covProb drawH covered (n - (keptTags honest cls tg keep z.2).length)
          (keptTags honest cls tg keep z.2) a := (covProb_of_covered hmono _ hc).symm
      _ ≤ _ := List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map_of_mem ha)
  have h0 : keptPot honest cls tg keep drawH covered n (OwnedCache.empty : OwnedCache Ω spec) =
      0 := by
    simp [keptPot, otherTags, OwnedCache.empty]
  have h1 : keptRate honest cls tg keep drawC drawH covered n
      (OwnedCache.empty : OwnedCache Ω spec) = avgCov₂ drawC drawH covered n [] := by
    simp [keptRate, keptTags, histTags, OwnedCache.empty]
  have hexp := expected_keptPot_le (n := n) (covered := covered) hcond htag oa hq
    OwnedCache.empty logged_empty
  rw [h0, h1, zero_add] at hexp
  exact (prEvent_le_tsum_prEvent_mul_cost _ _ _ hcost).trans hexp

end Potential

/-! ## The average of NUM2 with live positions -/

namespace Coverage

open Numerics.Num2

section Live

variable {S Λ : Type} [Fintype Λ]

/-- The uniform law on a nonempty finite type, pushed forward along `emb`. -/
noncomputable def embDraw [Nonempty Λ] (emb : Λ → S) : ProbComp S :=
  have : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
  (fun i => emb ((Fintype.equivFin Λ).symm i)) <$>
    ($ᵗ Fin (Fintype.card Λ) : ProbComp (Fin (Fintype.card Λ)))

/-- The expectation under `embDraw emb` is the average over the finite type. -/
theorem expDraw_embDraw [Nonempty Λ] (emb : Λ → S) (φ : S → ℝ≥0∞) :
    expDraw (embDraw emb) φ = (∑ b, φ (emb b)) / (Fintype.card Λ : ℝ≥0∞) := by
  have : NeZero (Fintype.card Λ) := ⟨Fintype.card_ne_zero⟩
  rw [expDraw, embDraw, tsum_prEvent_map_mul, tsum_fintype]
  have h : ∀ i : Fin (Fintype.card Λ),
      Pr{let y ← ($ᵗ Fin (Fintype.card Λ) : ProbComp (Fin (Fintype.card Λ)))}[y = i] =
        (Fintype.card Λ : ℝ≥0∞)⁻¹ := fun i => by
    rw [SampleableType.prEvent_uniformSample]
    simp [Finset.filter_eq']
  simp_rw [h]
  rw [← Finset.mul_sum, ENNReal.div_eq_inv_mul]
  congr 1
  exact Fintype.sum_equiv (Fintype.equivFin Λ).symm _ _ fun _ => rfl

/-- The probability of one value under `embDraw emb`, for an injective `emb`. -/
theorem prEvent_embDraw [Nonempty Λ] {emb : Λ → S} (hemb : Function.Injective emb) (b : Λ) :
    Pr{let y ← embDraw emb}[y = emb b] = 1 / (Fintype.card Λ : ℝ≥0∞) := by
  classical
  have h := expDraw_embDraw emb fun a => if a = emb b then 1 else 0
  rw [expDraw, tsum_eq_single (emb b) fun a ha => by simp [ha]] at h
  simpa [hemb.eq_iff] using h

/-- A value outside the range of `emb` has probability zero under `embDraw emb`. -/
theorem prEvent_embDraw_of_not_mem [Nonempty Λ] {emb : Λ → S} {a : S} (ha : ∀ b, emb b ≠ a) :
    Pr{let y ← embDraw emb}[y = a] = 0 := by
  classical
  have h := expDraw_embDraw emb fun a' => if a' = a then 1 else 0
  rw [expDraw, tsum_eq_single a fun a' ha' => by simp [ha']] at h
  simpa [ha] using h

variable (covered : List S → S → Prop) [∀ h, DecidablePred (covered h)]

theorem covProb_embDraw [Nonempty Λ] (emb : Λ → S) (r : ℕ) (h : List Λ) (a : S) :
    covProb (embDraw emb) covered r (h.map emb) a =
      ((Finset.univ.filter fun ω : Fin r → Λ =>
          covered ((List.ofFn ω ++ h).map emb) a).card : ℝ≥0∞) /
        (Fintype.card Λ : ℝ≥0∞) ^ r := by
  induction r generalizing h with
  | zero =>
    rw [covProb_zero]
    by_cases hc : covered (h.map emb) a <;> simp [hc]
  | succ r ih =>
    rw [covProb_succ, expDraw_embDraw]
    simp_rw [← List.map_cons, ih]
    rw [card_filter_ofFn_succ (fun l => covered (l.map emb) a), Nat.cast_sum]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, mul_assoc, pow_succ,
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (by finiteness))]

end Live

section Num2

variable {Pos Live : Type} {k m : ℕ}

/-- A signature at a live position, as a signature. -/
def liveSig (e : Live ↪ Pos) (b : Live × (Fin k → Fin m)) : Sig Pos k m := (e b.1, b.2)

theorem liveSig_injective (e : Live ↪ Pos) :
    Function.Injective (liveSig e : Live × (Fin k → Fin m) → Sig Pos k m) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext (e.injective h1) h2

/-- **NUM2 with live positions as the ideal coverage.** For candidates uniform on all signatures
and a history uniform on the signatures at live positions, a rational bound on
`avgCoveredFraction` is a bound on the ideal coverage. -/
theorem avgCov₂_le_of_live [Fintype Pos] [DecidableEq Pos] [Fintype Live]
    [Nonempty (Live × (Fin k → Fin m))] (e : Live ↪ Pos)
    (drawC : ProbComp (Sig Pos k m))
    (hdraw : ∀ a, Pr{let b ← drawC}[b = a] = 1 / (Fintype.card (Sig Pos k m) : ℝ≥0∞))
    (n : ℕ) {N D : ℕ} (hD : 0 < D) (hle : avgCoveredFraction e k m n ≤ (N : ℚ) / D) :
    avgCov₂ drawC (embDraw (liveSig e)) Covered n [] ≤ (N : ℝ≥0∞) / D := by
  have hΛ : 0 < Fintype.card (Live × (Fin k → Fin m)) := Fintype.card_pos
  have hS : 0 < Fintype.card (Sig Pos k m) :=
    Fintype.card_pos_iff.mpr ⟨liveSig e (Classical.arbitrary _)⟩
  have hcomm : ∑ a : Sig Pos k m, (Finset.univ.filter fun ω : Fin n → Live × (Fin k → Fin m) =>
        Covered ((List.ofFn ω).map (liveSig e)) a).card =
      ∑ ω : Fin n → Live × (Fin k → Fin m), (Finset.univ.filter fun a : Sig Pos k m =>
        Covered ((List.ofFn ω).map (liveSig e)) a).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hcov : ∀ a : Sig Pos k m, covProb (embDraw (liveSig e)) Covered n [] a =
      ((Finset.univ.filter fun ω : Fin n → Live × (Fin k → Fin m) =>
        Covered ((List.ofFn ω).map (liveSig e)) a).card : ℝ≥0∞) /
        (Fintype.card (Live × (Fin k → Fin m)) : ℝ≥0∞) ^ n := fun a => by
    simpa using covProb_embDraw Covered (liveSig e) n [] a
  have hleft : avgCov₂ drawC (embDraw (liveSig e)) Covered n [] =
      ((∑ ω : Fin n → Live × (Fin k → Fin m), (Finset.univ.filter fun a : Sig Pos k m =>
        Covered ((List.ofFn ω).map (liveSig e)) a).card : ℕ) : ℝ≥0∞) /
        ((Fintype.card (Live × (Fin k → Fin m)) ^ n * Fintype.card (Sig Pos k m) : ℕ) :
          ℝ≥0∞) := by
    rw [avgCov₂, expDraw_uniform drawC hdraw]
    simp_rw [hcov]
    rw [← hcomm, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, mul_assoc,
      ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (by finiteness))]
  have hH : ∀ ω : Fin n → Live × (Fin k → Fin m),
      toHistory e ω = (List.ofFn ω).map (liveSig e) := fun ω => by
    rw [List.map_ofFn]
    rfl
  have hright : avgCoveredFraction e k m n =
      ((∑ ω : Fin n → Live × (Fin k → Fin m), (Finset.univ.filter fun a : Sig Pos k m =>
        Covered ((List.ofFn ω).map (liveSig e)) a).card : ℕ) : ℚ) /
        ((Fintype.card (Live × (Fin k → Fin m)) ^ n * Fintype.card (Sig Pos k m) : ℕ) : ℚ) := by
    rw [avgCoveredFraction]
    simp_rw [hH, coveredFraction]
    rw [← Finset.sum_div, div_div, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [mul_comm]
  rw [hleft]
  rw [hright] at hle
  exact natCast_div_le_of_rat (Nat.mul_pos (Nat.pow_pos hΛ) hS) hD hle

end Num2

end Coverage

end ROM
