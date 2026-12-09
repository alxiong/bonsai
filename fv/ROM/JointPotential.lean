import ROM.Target
import ROM.CoveragePairs

/-!
# Joint potentials: several events charged against one query budget

A generic lemma for the shared-budget finish (`fv/plans/proof-shared-budget.md`), independent of
Bonsai. The lemmas of `ROM/Collision.lean`, `ROM/Target.lean` and `ROM/CoveragePairs.lean` each
bound one event by an expected potential and then bound the potential by the whole query budget.
Here the potentials are added before the budget is used, so that events that charge different
queries share one budget.

**Credits.** `Credit so P Φ` says that `Φ` is a potential for the event `P` under the handler
`so`: no step lowers `Φ`, and from a state without `P` one step reaches `P` with probability at
most `w` while it raises `Φ` by at least `w` on every outcome. These are the two hypotheses of
VCVio's `OracleComp.expected_credit_of_increments`.

- `Credit.prEvent_le`: from a state without `P`, the probability that a run ends in `P` is at
  most the expectation of the final potential.
- `Credit.or`: the sum of two potentials is a potential for the disjunction of their events.

**Two credits of the random oracle with owners.**

- `credit_freshHit`: the potential of `ROM.FreshHit` (`ROM/Target.lean`) that charges a fresh
  sample of a non-honest owner only at a point of a class `cls` that contains every point at
  which a hit is possible (`freshClassCount`). `ROM.freshBad_step` charges every fresh sample of
  a non-honest owner.
- `credit_pair`: the potential `ε * pairCount` of `ROM.PairHit` (`ROM/CoveragePairs.lean`).

**Statement** (`prEvent_freshHit_or_pairHit_le`). Run a computation from a state `s₀` whose
logged points are cached and that has no pair hit. If on every run the number of fresh samples of
non-honest owners at class points plus the number of linked pairs of the final log is at most
`N`, the probability of a fresh hit or a pair hit is at most `N * ε`. When the older entries of
the linked pairs are samples of non-honest owners outside the class, and each is in at most one
pair, `N` is the number of hash queries with non-honest owners: the two events cost `q * ε`
together, where the separate lemmas give `q * ε` each.
-/

open OracleSpec OracleComp ENNReal

namespace ROM

/-! ## Credits -/

section Credit

variable {ι σ : Type} {spec : OracleSpec ι}

/-- **A potential for an event.** No step of the handler `so` lowers `Φ`, and from a state
without `P` one step reaches `P` with probability at most some `w` and raises `Φ` by at least
`w` on every outcome. -/
structure Credit (so : QueryImpl spec (StateT σ ProbComp)) (P : σ → Prop) (Φ : σ → ℝ≥0∞) :
    Prop where
  /-- No step lowers the potential. -/
  mono : ∀ t s, ∀ z ∈ support ((so t).run s), Φ s ≤ Φ z.2
  /-- A step from a state without the event pays for the probability of the event. -/
  step : ∀ t s, ¬ P s → ∃ w, Pr{let z ← (so t).run s}[P z.2] ≤ w ∧
    ∀ z ∈ support ((so t).run s), w + Φ s ≤ Φ z.2

variable {so : QueryImpl spec (StateT σ ProbComp)} {P P₁ P₂ : σ → Prop} {Φ Φ₁ Φ₂ : σ → ℝ≥0∞}

/-- **The expected final potential bounds the event.** From a state without `P`, the probability
that a run ends in a state with `P` is at most the expectation of the final potential. -/
theorem Credit.prEvent_le (h : Credit so P Φ) {α : Type} (oa : OracleComp spec α) (s : σ)
    (hs : ¬ P s) :
    Pr{let z ← (simulateQ so oa).run s}[P z.2] ≤
      ∑' z, Pr{let u ← (simulateQ so oa).run s}[u = z] * Φ z.2 := by
  classical
  apply prEvent_le_expected_of_credit
  refine le_trans ?_ (expected_credit_of_increments so P Φ (fun t s z hz => h.mono t s z hz)
    h.step oa s)
  simp [hs]

/-- **Potentials add.** The sum of a potential for `P₁` and a potential for `P₂` is a potential
for `P₁ ∨ P₂`: a step pays for each event out of its own potential. -/
theorem Credit.or (h₁ : Credit so P₁ Φ₁) (h₂ : Credit so P₂ Φ₂) :
    Credit so (fun s => P₁ s ∨ P₂ s) (fun s => Φ₁ s + Φ₂ s) where
  mono t s z hz := add_le_add (h₁.mono t s z hz) (h₂.mono t s z hz)
  step t s hs := by
    obtain ⟨w₁, hw₁, hΦ₁⟩ := h₁.step t s fun h => hs (.inl h)
    obtain ⟨w₂, hw₂, hΦ₂⟩ := h₂.step t s fun h => hs (.inr h)
    refine ⟨w₁ + w₂, (prEvent_or_le _ _ _).trans (add_le_add hw₁ hw₂), fun z hz => ?_⟩
    calc w₁ + w₂ + (Φ₁ s + Φ₂ s) = (w₁ + Φ₁ s) + (w₂ + Φ₂ s) := by ac_rfl
      _ ≤ Φ₁ z.2 + Φ₂ z.2 := add_le_add (hΦ₁ z hz) (hΦ₂ z hz)

end Credit

/-! ## Fresh hits, charged at the points of a class -/

section FreshClass

variable {ι Ω : Type} {spec : OracleSpec ι} (honest : Ω → Bool) (cls : ι → Bool)

/-- The number of entries with non-honest owners at class points that the cache of `s₀` does not
hold. -/
def freshClassCount (s₀ s : OwnedCache Ω spec) : ℕ :=
  s.log.countP fun e => !honest e.1 && (s₀.cache e.2).isNone && cls e.2

variable {honest cls} {s₀ s : OwnedCache Ω spec} {hit : (t : ι) → spec.Range t → Prop}

/-- A state whose logged points are cached has no entry at a point that its own cache does not
hold. -/
theorem freshClassCount_self (hs₀ : s₀.Logged) : freshClassCount honest cls s₀ s₀ = 0 := by
  refine List.countP_eq_zero.mpr fun e he => ?_
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hs₀ e he)
  simp [hu]

variable (honest cls) in
/-- The fresh samples of non-honest owners at class points are among the samples of non-honest
owners at class points. -/
theorem freshClassCount_le (s₀ s : OwnedCache Ω spec) :
    freshClassCount honest cls s₀ s ≤ s.log.countP fun e => !honest e.1 && cls e.2 :=
  List.countP_mono_left fun e _ h => by
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1.1, h.2⟩

variable [DecidableEq ι] {o : Ω} {x : ι}

variable (honest cls s₀) in
theorem freshClassCount_record (u : spec.Range x) :
    freshClassCount honest cls s₀ (s.record o x u) =
      freshClassCount honest cls s₀ s +
        if (!honest o && (s₀.cache x).isNone && cls x) = true then 1 else 0 := by
  change List.countP _ ((o, x) :: s.log) = _
  rw [List.countP_cons, freshClassCount]

variable [∀ t, SampleableType (spec.Range t)] {ε : ℝ≥0∞}

/-- **The potential of fresh hits, charged at class points.** Let a uniform answer at any point
satisfy `hit` with probability at most `ε`, and let `hit` hold only at points of the class `cls`.
Then `ε` times the number of fresh samples of non-honest owners at class points is a potential
for a fresh hit. -/
theorem credit_freshHit
    (hε : ∀ t, Pr{let u ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[hit t u] ≤ ε)
    (hcls : ∀ t u, hit t u → cls t = true) (s₀ : OwnedCache Ω spec) :
    Credit (ownedRomImpl Ω spec) (FreshBad honest s₀ hit)
      (fun s => ε * freshClassCount honest cls s₀ s) where
  mono t s z hz := by
    rcases step_cases t s hz with h | ⟨o, x, u, -, -, h⟩
    · rw [h]
    · rw [h, freshClassCount_record]
      exact mul_le_mul_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) ε
  step t s hs := by
    have hlog : s.Logged := by_contra fun h => hs (.inl h)
    have hclean : ¬ FreshHit honest s₀ hit s := fun h => hs (.inr h)
    have hsame : (∀ z ∈ support ((ownedRomImpl Ω spec t).run s), z.2 = s) →
        ∃ w, Pr{let z ← (ownedRomImpl Ω spec t).run s}[FreshBad honest s₀ hit z.2] ≤ w ∧
          ∀ z ∈ support ((ownedRomImpl Ω spec t).run s),
            w + ε * freshClassCount honest cls s₀ s ≤
              ε * freshClassCount honest cls s₀ z.2 := fun h =>
      ⟨0, (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => by rw [h z hz]; exact hs).le,
        fun z hz => by rw [h z hz, zero_add]⟩
    rcases t with n | ⟨o, x⟩
    · refine hsame fun z hz => ?_
      rw [ownedRomImpl_run_inl, support_map] at hz
      obtain ⟨_, -, rfl⟩ := hz
      rfl
    cases hx : s.cache x with
    | some u =>
      refine hsame fun z hz => ?_
      rw [ownedRomImpl_run_of_some o hx, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
    | none =>
      rw [ownedRomImpl_run_of_none o hx]
      simp only [prEvent_map, support_map, Set.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      have hbad : ∀ u, FreshBad honest s₀ hit (s.record o x u) →
          honest o = false ∧ s₀.cache x = none ∧ hit x u := fun u h =>
        freshHit_record hlog hx hclean (h.resolve_left (not_not_intro (logged_record hlog u)))
      by_cases hc : (!honest o && (s₀.cache x).isNone && cls x) = true
      · refine ⟨ε, (prEvent_mono_of_support _ _ _ fun u _ h => (hbad u h).2.2).trans (hε x),
          fun u _ => ?_⟩
        rw [freshClassCount_record, ite_eq_left hc, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
          add_comm]
      · refine ⟨0, (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ h => hc ?_).le,
          fun u _ => ?_⟩
        · obtain ⟨ho, hnone, hh⟩ := hbad u h
          simp [ho, hnone, hcls x u hh]
        · rw [freshClassCount_record, ite_eq_right hc, zero_add, add_zero]

end FreshClass

/-! ## Pair hits -/

section Pair

variable {ι Ω : Type} {spec : OracleSpec ι} {link : Ω × ι → Ω × ι → Bool}
  {hit : (t : ι) → spec.Range t → (t' : ι) → spec.Range t' → Prop} [DecidableEq ι]
  [∀ t, SampleableType (spec.Range t)] {ε : ℝ≥0∞}

/-- **The potential of pair hits.** If a fresh answer of the newer entry of every linked pair
hits the older entry with probability at most `ε`, then `ε` times the number of linked pairs of
the log is a potential for a pair hit. -/
theorem credit_pair
    (hε : ∀ e e' : Ω × ι, link e e' = true → ∀ u' : spec.Range e'.2,
      Pr{let u ← ($ᵗ spec.Range e.2 : ProbComp (spec.Range e.2))}[hit e.2 u e'.2 u'] ≤ ε) :
    Credit (ownedRomImpl Ω spec) (PairBad link hit) (fun s => ε * pairCount link s.log) where
  mono t s z hz := by
    rcases step_cases t s hz with h | ⟨o, x, u, -, -, h⟩
    · rw [h]
    · rw [h]
      change _ ≤ ε * (pairCount link ((o, x) :: s.log) : ℕ)
      rw [pairCount_cons]
      exact mul_le_mul_right (Nat.cast_le.mpr (Nat.le_add_left _ _)) ε
  step t s hs := pairBad_step hε t s hs

omit [DecidableEq ι] [∀ t, SampleableType (spec.Range t)] in
/-- A log without linked pairs has no pair hit. -/
theorem not_pairHit_of_pairCount_eq_zero {s : OwnedCache Ω spec}
    (h : pairCount link s.log = 0) : ¬ PairHit link hit s := by
  rintro ⟨l₁, e, l₂, hl, e', he', hlink, -⟩
  rw [hl] at h
  clear hl
  induction l₁ with
  | nil =>
    rw [List.nil_append, pairCount_cons] at h
    exact absurd hlink (by
      have := List.countP_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right h) e' he'
      simpa using this)
  | cons a l₁ ih =>
    rw [List.cons_append, pairCount_cons] at h
    exact ih (Nat.eq_zero_of_add_eq_zero_left h)

end Pair

/-! ## A fresh hit or a pair hit, on one budget -/

section Joint

variable {ι Ω : Type} {spec : OracleSpec ι} [DecidableEq ι] [∀ t, SampleableType (spec.Range t)]
  {honest : Ω → Bool} {cls : ι → Bool} {hitF : (t : ι) → spec.Range t → Prop}
  {link : Ω × ι → Ω × ι → Bool}
  {hitP : (t : ι) → spec.Range t → (t' : ι) → spec.Range t' → Prop} {ε : ℝ≥0∞}

/-- **A fresh hit or a pair hit, on one budget.** Let a uniform answer at any point satisfy
`hitF` with probability at most `ε`, only at points of the class `cls`, and let a fresh answer of
the newer entry of every linked pair hit the older entry with probability at most `ε`. Run a
computation from a state `s₀` whose logged points are cached and that has no pair hit. If on
every run the number of fresh samples of non-honest owners at class points plus the number of
linked pairs of the final log is at most `N`, then the probability of a fresh hit or a pair hit
is at most `N * ε`. -/
theorem prEvent_freshHit_or_pairHit_le
    (hεF : ∀ t, Pr{let u ← ($ᵗ spec.Range t : ProbComp (spec.Range t))}[hitF t u] ≤ ε)
    (hcls : ∀ t u, hitF t u → cls t = true)
    (hεP : ∀ e e' : Ω × ι, link e e' = true → ∀ u' : spec.Range e'.2,
      Pr{let u ← ($ᵗ spec.Range e.2 : ProbComp (spec.Range e.2))}[hitP e.2 u e'.2 u'] ≤ ε)
    {α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α) {s₀ : OwnedCache Ω spec}
    (hs₀ : s₀.Logged) (h0 : ¬ PairHit link hitP s₀) {N : ℕ}
    (hN : ∀ z ∈ support ((simulateQ (ownedRomImpl Ω spec) oa).run s₀),
      freshClassCount honest cls s₀ z.2 + pairCount link z.2.log ≤ N) :
    Pr{let z ← (simulateQ (ownedRomImpl Ω spec) oa).run s₀}[
        FreshHit honest s₀ hitF z.2 ∨ PairHit link hitP z.2] ≤ N * ε := by
  have hcredit := (credit_freshHit (honest := honest) hεF hcls s₀).or (credit_pair hεP)
  calc _ ≤ Pr{let z ← (simulateQ (ownedRomImpl Ω spec) oa).run s₀}[
        FreshBad honest s₀ hitF z.2 ∨ PairBad link hitP z.2] :=
        prEvent_mono _ _ _ fun z h => h.imp .inr .inr
    _ ≤ _ := hcredit.prEvent_le oa s₀ (by
        rintro (h | h | h)
        · exact not_freshBad_self hs₀ h
        · exact h hs₀
        · exact h0 h)
    _ ≤ N * ε := tsum_prEvent_mul_le_of_forall_mem_support _ fun z hz => by
        rw [← mul_add, mul_comm, ← Nat.cast_add]
        exact mul_le_mul_left (Nat.cast_le.mpr (hN z hz)) ε

end Joint

end ROM
