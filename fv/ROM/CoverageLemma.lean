import ROM.Collision

/-!
# Coverage of a fresh answer by an adaptively built history

A generic lemma for the direct finish (`fv/plans/proof-coverage.md`, B3; `fv/plans/proof-direct.md`,
hop G2 → G3), independent of Bonsai. It is the adaptive part of the FORS coverage bound.

**Setting.** A computation queries the lazily sampled random oracle with owners
(`ROM.ownedRomImpl`). `cls : ι → Bool` selects a class of points, the *digest points*, and
`tg : (t : ι) → spec.Range t → S` reads a *tag* off an answer. In a state `s`:

- the *history* `histTags s` is the list of the tags of the answers at the logged class points
  with an honest owner, and `histCount s` is the number of these points;
- `otherTags s` is the list of the tags of the answers at the logged class points with a
  non-honest owner.

`covered : List S → S → Prop` says that a history covers a tag. It is monotone: a history with
one more entry covers what the history covers. `draw : ProbComp S` is the law of the tag of a
fresh answer at a class point (`htag`).

**The ideal average.** `covProb draw covered r h a` is the probability that the tag `a` is covered
by the history `h` extended by `r` independent draws, and `avgCov draw covered r h` is its
average over a drawn tag `a`. `avgCov draw covered n []` is the coverage of the ideal experiment:
`n` independent tags, then one independent candidate.

**Statement** (`prEvent_coveredHit_le`). Run a computation that makes at most `q` hash queries
with non-honest owners, from the empty cache. The probability that, at the end, the history has
at most `n` entries and covers the tag of some class point with a non-honest owner is at most
`q * avgCov draw covered n []`.

**Hypotheses.** Only two: the tag of a fresh answer at every class point has the law `draw`, and
`covered` is monotone. Ownership is by sampling, so the two hypotheses that an application must
check are on its side: that the history of its event consists of answers at class points *sampled*
by honest queries, and that the candidate was *sampled* by a non-honest query. The bound on the
length of the history is part of the event. The answers of the history enter the event only
through their tags and through `covered`.

**Proof.** The potential of a state with `c ≤ n` history entries is the sum, over the class
points with non-honest owners, of `covProb (n - c) history tag`. A fresh honest class sample
leaves its expectation unchanged (the definition of `covProb` at a successor), or sets it to zero
when the history exceeds `n`. A fresh non-honest class sample adds `avgCov (n - c) history` in
expectation, and `avgCov (n - c) history` itself has constant expectation under honest class
samples (`avgCov_succ`). So the expected final potential is at most `q` times the initial value
of `avgCov`, by induction on the computation with its query budget (`expected_covPot_le`). On the
event, the final potential is at least 1 by monotonicity (`covProb_of_covered`). The selection of
the candidate among the non-honest class points is adaptive; the sum over them is the union
bound.

**Constant.** `1 * q * avgCov n []`: one unit of the ideal average per non-honest query.
-/

open OracleSpec OracleComp ENNReal

namespace ROM

/-! ## The ideal average -/

section Ideal

variable {S : Type} (draw : ProbComp S) (covered : List S → S → Prop)

/-- The expectation of `φ` under the law `draw`. -/
noncomputable def expDraw (φ : S → ℝ≥0∞) : ℝ≥0∞ := ∑' a, Pr{let b ← draw}[b = a] * φ a

open Classical in
/-- The probability that the tag `a` is covered by the history `h` extended by `r` independent
draws. -/
noncomputable def covProb : ℕ → List S → S → ℝ≥0∞
  | 0, h, a => if covered h a then 1 else 0
  | r + 1, h, a => expDraw draw fun b => covProb r (b :: h) a

/-- The probability that a drawn tag is covered by the history `h` extended by `r` independent
draws. At `h = []` it is the coverage of the ideal experiment with `r` signatures. -/
noncomputable def avgCov (r : ℕ) (h : List S) : ℝ≥0∞ :=
  expDraw draw fun a => covProb draw covered r h a

variable {draw covered}

theorem covProb_zero (h : List S) (a : S) [Decidable (covered h a)] :
    covProb draw covered 0 h a = if covered h a then 1 else 0 := by
  rw [covProb]
  congr

theorem covProb_succ (r : ℕ) (h : List S) (a : S) :
    covProb draw covered (r + 1) h a = expDraw draw fun b => covProb draw covered r (b :: h) a := by
  rw [covProb]

theorem expDraw_const (c : ℝ≥0∞) : expDraw draw (fun _ => c) = c := by
  rw [expDraw, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

theorem expDraw_mono {φ ψ : S → ℝ≥0∞} (h : ∀ a, φ a ≤ ψ a) : expDraw draw φ ≤ expDraw draw ψ :=
  tsum_le_tsum fun a => mul_le_mul_right (h a) _

/-- A history that covers a tag covers it after any number of further draws. -/
theorem covProb_of_covered (hmono : ∀ h b a, covered h a → covered (b :: h) a) (r : ℕ)
    {h : List S} {a : S} (hc : covered h a) : covProb draw covered r h a = 1 := by
  induction r generalizing h with
  | zero => simp [covProb, hc]
  | succ r ih =>
    rw [covProb]
    have : (fun b => covProb draw covered r (b :: h) a) = fun _ => 1 :=
      funext fun b => ih (hmono h b a hc)
    rw [this, expDraw_const]

theorem covProb_le_one (r : ℕ) (h : List S) (a : S) : covProb draw covered r h a ≤ 1 := by
  induction r generalizing h with
  | zero =>
    rw [covProb]
    split <;> simp
  | succ r ih =>
    rw [covProb]
    exact (expDraw_mono fun b => ih (b :: h)).trans (expDraw_const 1).le

/-- One further draw of the history, taken first: the average over the candidate commutes with
the average over the draw. -/
theorem avgCov_succ (r : ℕ) (h : List S) :
    avgCov draw covered (r + 1) h = expDraw draw fun b => avgCov draw covered r (b :: h) := by
  simp only [avgCov, covProb, expDraw, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => mul_left_comm _ _ _

theorem avgCov_le_one (r : ℕ) (h : List S) : avgCov draw covered r h ≤ 1 :=
  (expDraw_mono fun a => covProb_le_one r h a).trans (expDraw_const 1).le

end Ideal

/-! ## History and candidates of a state -/

section State

variable {ι Ω S : Type} {spec : OracleSpec ι} (honest : Ω → Bool) (cls : ι → Bool)
  (tg : (t : ι) → spec.Range t → S)

/-- The tag of the cached answer at a point. -/
def tagAt (s : OwnedCache Ω spec) (t : ι) : Option S := (s.cache t).map (tg t)

/-- The history of a state: the tags of the answers at the logged class points with an honest
owner, newest first. -/
def histTags (s : OwnedCache Ω spec) : List S :=
  s.log.filterMap fun e => if honest e.1 && cls e.2 then tagAt tg s e.2 else none

/-- The tags of the answers at the logged class points with a non-honest owner, newest first. -/
def otherTags (s : OwnedCache Ω spec) : List S :=
  s.log.filterMap fun e => if !honest e.1 && cls e.2 then tagAt tg s e.2 else none

/-- The number of logged class points with an honest owner. -/
def histCount (s : OwnedCache Ω spec) : ℕ := s.log.countP fun e => honest e.1 && cls e.2

variable {honest cls tg} {s : OwnedCache Ω spec}

/-- The tag of a cached answer at a logged class point with an honest owner is in the history. -/
theorem mem_histTags {o : Ω} {t : ι} {u : spec.Range t} (hmem : (o, t) ∈ s.log)
    (ho : honest o = true) (ht : cls t = true) (hu : s.cache t = some u) :
    tg t u ∈ histTags honest cls tg s :=
  List.mem_filterMap.mpr ⟨(o, t), hmem, by simp [ho, ht, tagAt, hu]⟩

/-- The tag of a cached answer at a logged class point with a non-honest owner is a candidate. -/
theorem mem_otherTags {o : Ω} {t : ι} {u : spec.Range t} (hmem : (o, t) ∈ s.log)
    (ho : honest o = false) (ht : cls t = true) (hu : s.cache t = some u) :
    tg t u ∈ otherTags honest cls tg s :=
  List.mem_filterMap.mpr ⟨(o, t), hmem, by simp [ho, ht, tagAt, hu]⟩

variable [DecidableEq ι] {o : Ω} {x : ι}

theorem tagAt_record_of_mem (hs : s.Logged) (hx : s.cache x = none) (u : spec.Range x)
    {e : Ω × ι} (he : e ∈ s.log) : tagAt tg (s.record o x u) e.2 = tagAt tg s e.2 := by
  rw [tagAt, tagAt, record_cache_of_mem hs hx u he]

theorem tagAt_record_self (u : spec.Range x) : tagAt tg (s.record o x u) x = some (tg x u) := by
  simp [tagAt, OwnedCache.record]

/-- The history after a fresh sample. -/
theorem histTags_record (hs : s.Logged) (hx : s.cache x = none) (u : spec.Range x) :
    histTags honest cls tg (s.record o x u) =
      (if honest o && cls x then [tg x u] else []) ++ histTags honest cls tg s := by
  have htail : (s.log.filterMap fun e =>
      if honest e.1 && cls e.2 then tagAt tg (s.record o x u) e.2 else none) =
      histTags honest cls tg s :=
    List.filterMap_congr fun e he => by rw [tagAt_record_of_mem hs hx u he]
  change List.filterMap _ ((o, x) :: s.log) = _
  rw [List.filterMap_cons]
  cases hc : honest o && cls x
  · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
    exact htail
  · simp only [↓reduceIte, tagAt_record_self, List.singleton_append]
    rw [htail]

/-- The candidates after a fresh sample. -/
theorem otherTags_record (hs : s.Logged) (hx : s.cache x = none) (u : spec.Range x) :
    otherTags honest cls tg (s.record o x u) =
      (if !honest o && cls x then [tg x u] else []) ++ otherTags honest cls tg s := by
  have htail : (s.log.filterMap fun e =>
      if !honest e.1 && cls e.2 then tagAt tg (s.record o x u) e.2 else none) =
      otherTags honest cls tg s :=
    List.filterMap_congr fun e he => by rw [tagAt_record_of_mem hs hx u he]
  change List.filterMap _ ((o, x) :: s.log) = _
  rw [List.filterMap_cons]
  cases hc : !honest o && cls x
  · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
    exact htail
  · simp only [↓reduceIte, tagAt_record_self, List.singleton_append]
    rw [htail]

omit [DecidableEq ι] in
theorem histCount_empty : histCount honest cls (OwnedCache.empty : OwnedCache Ω spec) = 0 := rfl

/-- The length of the history after a fresh sample. -/
theorem histCount_record (u : spec.Range x) :
    histCount honest cls (s.record o x u) =
      histCount honest cls s + if honest o && cls x then 1 else 0 := by
  change List.countP _ ((o, x) :: s.log) = _
  rw [List.countP_cons]
  rfl

end State

/-! ## The potential -/

section Potential

variable {ι Ω S : Type} {spec : OracleSpec ι} (honest : Ω → Bool) (cls : ι → Bool)
  (tg : (t : ι) → spec.Range t → S) (draw : ProbComp S) (covered : List S → S → Prop) (n : ℕ)

/-- The potential of a state whose history has `c ≤ n` entries: the sum, over the candidates, of
the probability that `n - c` further draws of the history cover the candidate. It is zero when
the history has more than `n` entries. -/
noncomputable def covPot (s : OwnedCache Ω spec) : ℝ≥0∞ :=
  if histCount honest cls s ≤ n then
    ((otherTags honest cls tg s).map
      (covProb draw covered (n - histCount honest cls s) (histTags honest cls tg s))).sum
  else 0

/-- The expected increment of the potential at a fresh candidate: the probability that a drawn
tag is covered by the history after `n - c` further draws. It is zero when the history has more
than `n` entries. -/
noncomputable def covRate (s : OwnedCache Ω spec) : ℝ≥0∞ :=
  if histCount honest cls s ≤ n then
    avgCov draw covered (n - histCount honest cls s) (histTags honest cls tg s)
  else 0

variable {honest cls tg draw covered n}

/-- A weighted sum of sums over a list is the sum over the list of the weighted sums. -/
theorem tsum_mul_list_sum {α β : Type} (w : α → ℝ≥0∞) (φ : α → β → ℝ≥0∞) (l : List β) :
    ∑' u, w u * (l.map (φ u)).sum = (l.map fun a => ∑' u, w u * φ u a).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    rw [tsum_add, ih]

section Record

variable [DecidableEq ι] {s : OwnedCache Ω spec} {o : Ω} {x : ι}

theorem covPot_record_of_not_cls (hs : s.Logged) (hx : s.cache x = none) (hcls : cls x = false)
    (u : spec.Range x) :
    covPot honest cls tg draw covered n (s.record o x u) =
      covPot honest cls tg draw covered n s := by
  unfold covPot
  rw [histCount_record, histTags_record hs hx, otherTags_record hs hx]
  simp [hcls]

theorem covRate_record_of_not_cls (hs : s.Logged) (hx : s.cache x = none) (hcls : cls x = false)
    (u : spec.Range x) :
    covRate honest cls tg draw covered n (s.record o x u) =
      covRate honest cls tg draw covered n s := by
  unfold covRate
  rw [histCount_record, histTags_record hs hx]
  simp [hcls]

theorem covPot_record_honest (hs : s.Logged) (hx : s.cache x = none) (hcls : cls x = true)
    (ho : honest o = true) (u : spec.Range x) :
    covPot honest cls tg draw covered n (s.record o x u) =
      if histCount honest cls s + 1 ≤ n then
        ((otherTags honest cls tg s).map
          (covProb draw covered (n - (histCount honest cls s + 1))
            (tg x u :: histTags honest cls tg s))).sum
      else 0 := by
  unfold covPot
  rw [histCount_record, histTags_record hs hx, otherTags_record hs hx]
  simp [hcls, ho]

theorem covRate_record_honest (hs : s.Logged) (hx : s.cache x = none) (hcls : cls x = true)
    (ho : honest o = true) (u : spec.Range x) :
    covRate honest cls tg draw covered n (s.record o x u) =
      if histCount honest cls s + 1 ≤ n then
        avgCov draw covered (n - (histCount honest cls s + 1))
          (tg x u :: histTags honest cls tg s)
      else 0 := by
  unfold covRate
  rw [histCount_record, histTags_record hs hx]
  simp [hcls, ho]

theorem covPot_record_other (hs : s.Logged) (hx : s.cache x = none) (hcls : cls x = true)
    (ho : honest o = false) (u : spec.Range x) :
    covPot honest cls tg draw covered n (s.record o x u) =
      (if histCount honest cls s ≤ n then
        covProb draw covered (n - histCount honest cls s) (histTags honest cls tg s) (tg x u)
      else 0) + covPot honest cls tg draw covered n s := by
  unfold covPot
  rw [histCount_record, histTags_record hs hx, otherTags_record hs hx]
  by_cases hc : histCount honest cls s ≤ n <;> simp [hcls, ho, hc]

theorem covRate_record_other (hs : s.Logged) (hx : s.cache x = none) (hcls : cls x = true)
    (ho : honest o = false) (u : spec.Range x) :
    covRate honest cls tg draw covered n (s.record o x u) =
      covRate honest cls tg draw covered n s := by
  unfold covRate
  rw [histCount_record, histTags_record hs hx]
  simp [hcls, ho]

end Record

variable [∀ t, SampleableType (spec.Range t)]

/-- The expectation of a function of the tag of a fresh answer at a class point is its
expectation under `draw`. -/
theorem tsum_tag_eq_expDraw
    (htag : ∀ x, cls x = true → ∀ a : S,
      Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[tg x u = a] =
        Pr{let b ← draw}[b = a])
    {x : ι} (hx : cls x = true) (φ : S → ℝ≥0∞) :
    ∑' u, Pr{let y ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[y = u] * φ (tg x u) =
      expDraw draw φ := by
  rw [← tsum_prEvent_map_mul ($ᵗ spec.Range x : ProbComp (spec.Range x)) (tg x) φ, expDraw]
  refine tsum_congr fun a => ?_
  rw [prEvent_map, htag x hx a]

/-- The weights of a fresh answer sum to one. -/
theorem tsum_uniform_mul_const (x : ι) (c : ℝ≥0∞) :
    ∑' u, Pr{let y ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[y = u] * c = c := by
  rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]

variable [DecidableEq ι]

/-- A fresh honest class sample does not raise the potential in expectation. -/
theorem tsum_covPot_record_honest_le
    (htag : ∀ x, cls x = true → ∀ a : S,
      Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[tg x u = a] =
        Pr{let b ← draw}[b = a])
    {s : OwnedCache Ω spec} (hs : s.Logged) {o : Ω} {x : ι} (hx : s.cache x = none)
    (hcls : cls x = true) (ho : honest o = true) :
    ∑' u, Pr{let y ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[y = u] *
        covPot honest cls tg draw covered n (s.record o x u) ≤
      covPot honest cls tg draw covered n s := by
  simp only [covPot_record_honest hs hx hcls ho]
  by_cases hc : histCount honest cls s + 1 ≤ n
  · have hc' : histCount honest cls s ≤ n := Nat.le_of_succ_le hc
    obtain ⟨r, hr⟩ : ∃ r, n - histCount honest cls s = r + 1 := ⟨n - histCount honest cls s - 1, by omega⟩
    have hr' : n - (histCount honest cls s + 1) = r := by omega
    simp only [hc, ↓reduceIte, hr']
    rw [tsum_mul_list_sum, covPot, ite_eq_left hc', hr]
    refine le_of_eq (congrArg List.sum (List.map_congr_left fun a _ => ?_))
    rw [covProb_succ]
    exact tsum_tag_eq_expDraw htag hcls fun b =>
      covProb draw covered r (b :: histTags honest cls tg s) a
  · simp [hc]

/-- A fresh honest class sample does not raise the rate in expectation. -/
theorem tsum_covRate_record_honest_le
    (htag : ∀ x, cls x = true → ∀ a : S,
      Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[tg x u = a] =
        Pr{let b ← draw}[b = a])
    {s : OwnedCache Ω spec} (hs : s.Logged) {o : Ω} {x : ι} (hx : s.cache x = none)
    (hcls : cls x = true) (ho : honest o = true) :
    ∑' u, Pr{let y ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[y = u] *
        covRate honest cls tg draw covered n (s.record o x u) ≤
      covRate honest cls tg draw covered n s := by
  simp only [covRate_record_honest hs hx hcls ho]
  by_cases hc : histCount honest cls s + 1 ≤ n
  · have hc' : histCount honest cls s ≤ n := Nat.le_of_succ_le hc
    obtain ⟨r, hr⟩ : ∃ r, n - histCount honest cls s = r + 1 := ⟨n - histCount honest cls s - 1, by omega⟩
    have hr' : n - (histCount honest cls s + 1) = r := by omega
    simp only [hc, ↓reduceIte, hr']
    rw [covRate, ite_eq_left hc', hr, avgCov_succ]
    exact le_of_eq (tsum_tag_eq_expDraw htag hcls fun b =>
      avgCov draw covered r (b :: histTags honest cls tg s))
  · simp [hc]

/-- A fresh non-honest class sample raises the potential by the rate, in expectation. -/
theorem tsum_covPot_record_other
    (htag : ∀ x, cls x = true → ∀ a : S,
      Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[tg x u = a] =
        Pr{let b ← draw}[b = a])
    {s : OwnedCache Ω spec} (hs : s.Logged) {o : Ω} {x : ι} (hx : s.cache x = none)
    (hcls : cls x = true) (ho : honest o = false) :
    ∑' u, Pr{let y ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[y = u] *
        covPot honest cls tg draw covered n (s.record o x u) =
      covRate honest cls tg draw covered n s + covPot honest cls tg draw covered n s := by
  simp only [covPot_record_other hs hx hcls ho, mul_add]
  rw [tsum_add, tsum_uniform_mul_const]
  congr 1
  by_cases hc : histCount honest cls s ≤ n
  · simp only [hc, ↓reduceIte, covRate, avgCov]
    exact tsum_tag_eq_expDraw htag hcls
      (covProb draw covered (n - histCount honest cls s) (histTags honest cls tg s))
  · simp [hc, covRate]

/-- **One fresh sample.** From a state whose logged points are cached, a fresh sample by the
owner `o` at `x` changes the potential plus `m` times the rate, in expectation, by at most the
rate if the owner is not honest, and not at all otherwise. -/
theorem covPot_record_le
    (htag : ∀ x, cls x = true → ∀ a : S,
      Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[tg x u = a] =
        Pr{let b ← draw}[b = a])
    {s : OwnedCache Ω spec} (hs : s.Logged) {o : Ω} {x : ι} (hx : s.cache x = none) (m : ℕ) :
    ∑' u, Pr{let y ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[y = u] *
        (covPot honest cls tg draw covered n (s.record o x u) +
          m * covRate honest cls tg draw covered n (s.record o x u)) ≤
      covPot honest cls tg draw covered n s +
        (m + if honest o then 0 else 1 : ℕ) * covRate honest cls tg draw covered n s := by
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
    simp only [covPot_record_of_not_cls hs hx hcls, covRate_record_of_not_cls hs hx hcls,
      tsum_uniform_mul_const]
    gcongr
    exact Nat.le_add_right _ _
  | true =>
    cases ho : honest o with
    | true =>
      simp only [↓reduceIte, add_zero]
      exact add_le_add (tsum_covPot_record_honest_le htag hs hx hcls ho)
        (mul_le_mul_right (tsum_covRate_record_honest_le htag hs hx hcls ho) _)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [tsum_covPot_record_other htag hs hx hcls ho]
      simp only [covRate_record_other hs hx hcls ho, tsum_uniform_mul_const]
      push_cast
      rw [add_mul, one_mul]
      refine le_of_eq ?_
      ac_rfl

/-- **The expected final potential.** For a computation that makes at most `q` hash queries with
non-honest owners, run from a state whose logged points are cached, the expectation of the final
potential is at most the initial potential plus `q` times the initial rate. -/
theorem expected_covPot_le
    (htag : ∀ x, cls x = true → ∀ a : S,
      Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[tg x u = a] =
        Pr{let b ← draw}[b = a])
    {α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α) {q : ℕ}
    (hq : IsQueryBoundP oa (IsOtherQuery honest) q) (s : OwnedCache Ω spec) (hs : s.Logged) :
    ∑' z, Pr{let u ← (simulateQ (ownedRomImpl Ω spec) oa).run s}[u = z] *
        covPot honest cls tg draw covered n z.2 ≤
      covPot honest cls tg draw covered n s + q * covRate honest cls tg draw covered n s := by
  induction oa using OracleComp.inductionOn generalizing q s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, tsum_prEvent_pure_mul]
    exact le_self_add
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    obtain ⟨hpos, hk⟩ := hq
    rw [simulateQ_query_bind, StateT.run_bind, tsum_prEvent_bind_mul]
    -- the continuation, by induction
    have hcont : ∑' z₁, Pr{let u ← (ownedRomImpl Ω spec t).run s}[u = z₁] *
        (∑' z, Pr{let u ← (simulateQ (ownedRomImpl Ω spec) (k z₁.1)).run z₁.2}[u = z] *
          covPot honest cls tg draw covered n z.2) ≤
        ∑' z₁, Pr{let u ← (ownedRomImpl Ω spec t).run s}[u = z₁] *
          (covPot honest cls tg draw covered n z₁.2 +
            (if IsOtherQuery honest t then q - 1 else q : ℕ) *
              covRate honest cls tg draw covered n z₁.2) := by
      refine tsum_le_tsum fun z₁ => ?_
      by_cases hz : z₁ ∈ support ((ownedRomImpl Ω spec t).run s)
      · refine mul_le_mul_right (ih z₁.1 (hk z₁.1) z₁.2 ?_) _
        rcases step_cases t s hz with h | ⟨o, x, u, -, -, h⟩ <;> rw [h]
        exacts [hs, logged_record hs u]
      · simp [prEvent_eq_zero_of_not_mem_support _ hz]
    refine hcont.trans ?_
    -- a step that leaves the state unchanged
    have hsame : ∀ m : ℕ, m ≤ q →
        covPot honest cls tg draw covered n s + m * covRate honest cls tg draw covered n s ≤
          covPot honest cls tg draw covered n s + q * covRate honest cls tg draw covered n s :=
      fun m hm => by gcongr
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
        refine (covPot_record_le htag hs hx _).trans (le_of_eq ?_)
        congr 3
        cases ho : honest o with
        | true => simp [IsOtherQuery, ho]
        | false =>
          have hq0 : 0 < q := hpos.resolve_left (by simp [IsOtherQuery, ho])
          simp only [IsOtherQuery, ho, ↓reduceIte, Bool.false_eq_true]
          omega

/-- **Coverage of a fresh answer by an adaptively built history.** Let the tag of a fresh answer
at every class point have the law `draw`, and let `covered` be monotone in the history. Run a
computation that makes at most `q` hash queries with non-honest owners against the random oracle
with owners, from the empty cache. The probability that, at the end, the history (the tags of the
class points sampled by honest queries) has at most `n` entries and covers the tag of some class
point sampled by a non-honest query is at most `q` times the coverage of the ideal experiment
with `n` independent tags. -/
theorem prEvent_coveredHit_le
    (hmono : ∀ h b a, covered h a → covered (b :: h) a)
    (htag : ∀ x, cls x = true → ∀ a : S,
      Pr{let u ← ($ᵗ spec.Range x : ProbComp (spec.Range x))}[tg x u = a] =
        Pr{let b ← draw}[b = a])
    {α : Type} (oa : OracleComp (unifSpec + ownedSpec Ω spec) α) {q : ℕ}
    (hq : IsQueryBoundP oa (IsOtherQuery honest) q) (n : ℕ) :
    Pr{let z ← (simulateQ (ownedRomImpl Ω spec) oa).run OwnedCache.empty}[
        histCount honest cls z.2 ≤ n ∧
          ∃ a ∈ otherTags honest cls tg z.2, covered (histTags honest cls tg z.2) a] ≤
      q * avgCov draw covered n [] := by
  have hcost : ∀ z : α × OwnedCache Ω spec,
      (histCount honest cls z.2 ≤ n ∧
        ∃ a ∈ otherTags honest cls tg z.2, covered (histTags honest cls tg z.2) a) →
        1 ≤ covPot honest cls tg draw covered n z.2 := by
    rintro z ⟨hn, a, ha, hc⟩
    rw [covPot, ite_eq_left hn]
    calc (1 : ℝ≥0∞) = covProb draw covered (n - histCount honest cls z.2)
          (histTags honest cls tg z.2) a := (covProb_of_covered hmono _ hc).symm
      _ ≤ _ := List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map_of_mem ha)
  have h0 : covPot honest cls tg draw covered n (OwnedCache.empty : OwnedCache Ω spec) = 0 := by
    simp [covPot, otherTags, OwnedCache.empty]
  have h1 : covRate honest cls tg draw covered n (OwnedCache.empty : OwnedCache Ω spec) =
      avgCov draw covered n [] := by
    simp [covRate, histCount, histTags, OwnedCache.empty]
  have hexp := expected_covPot_le (n := n) (draw := draw) (covered := covered) htag oa hq
    OwnedCache.empty logged_empty
  rw [h0, h1, zero_add] at hexp
  exact (prEvent_le_tsum_prEvent_mul_cost _ _ _ hcost).trans hexp

end Potential

end ROM
