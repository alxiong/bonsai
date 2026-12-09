import ROM.SharedBudget
import ROM.CoverageRegularBound

/-!
# Shared budget, regular keys: the target hits and the accepted randomizers

For a regular key, the target hits of `ROM/SharedBudget.lean` and the event that the signer
accepts a randomizer that the adversary prepared (`ROM.Coverage.BadAt`,
`ROM/CoverageRegularGuess.lean`) are bounded together by `q / (2^160 - (q + 2^32))`, the bound
that `ROM.Coverage.prEvent_badAt_le` gives for the second event alone.

Plan: `fv/plans/proof-shared-budget.md` (accounting); `fv/plans/proof-coverage.md` (regular
keys).

**Headline** (`prEvent_targetWin_or_badAt_le`). For an adversary of cost at most `q` with
`q + 2^32 < 2^160`, in the run of the direct finish of a regular key: the probability that the
adversary's output shows a collision of F, H or T, a digit-hash collision or the preimage of a
derived sibling, or that the run ends in a state that is not dirty with a signed message whose
accepted digest point has a non-honest owner, is at most `q / (2^160 - (q + 2^32))`.

**The two potentials charge different queries.** The potential of the accepted randomizers
(`ROM.Coverage.guessPot`) grows, in expectation, only at a fresh answer at a point of the digest
D: a fresh answer at another point adds no live pair (`guessPot_record_le`). The potential of the
target hits charges the fresh answers at the points that are not message-dependent
(`ROM.Shared.JointHit`). So the two events are bounded by expectations of counts of disjoint sets
of queries of the adversary:

- `expected_guessCount_le`: `guessPot + w/2^9 · (q − #D)` has non-increasing expectation over the
  adversary's stage, where `#D` is the number of digest points with a non-honest owner
  (`otherDigests`). It is `ROM.Coverage.expected_guessPot_le` with the count of the digest queries
  in place of the number of all hash queries.
- `prEvent_badAt_le_tsum`: hence the probability of the event is at most the expectation of
  `w/2^9 · #D` at the end of the stage, and at the end of the run
  (`prEvent_suffix_badAt_le_tsum`).
- `ROM.Credit.prEvent_le` with `ROM.credit_freshHit` gives the expectation of `2^-160` times the
  number of charged samples for the target hits.

The two counts are together at most the number of hash queries with non-honest owners, and
`w/2^9 = 1 / (2^160 - (q + 2^32)) ≥ 2^-160`.
-/

open OracleSpec OracleComp ENNReal

namespace ROM

open Surface Surface.Spec Surface.Oracle Surface.Games Bonsai Bonsai.Coverage

/-- An expectation over a first stage is at most the expectation, over the first stage and a
continuation, of a functional that dominates it on every outcome of the continuation. -/
theorem tsum_prEvent_le_bind {α β : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (φ : α → ℝ≥0∞) (ψ : β → ℝ≥0∞) (h : ∀ a ∈ support mx, ∀ b ∈ support (f a), φ a ≤ ψ b) :
    ∑' a, Pr{let u ← mx}[u = a] * φ a ≤ ∑' b, Pr{let u ← mx >>= f}[u = b] * ψ b := by
  rw [tsum_prEvent_bind_mul]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support mx
  · refine mul_le_mul_right ?_ _
    refine le_trans (le_of_eq (tsum_prEvent_mul_of_const_on_support (f a) (f := fun _ => φ a)
      fun _ _ => rfl).symm) (tsum_le_tsum fun b => ?_)
    by_cases hb : b ∈ support (f a)
    · exact mul_le_mul_right (h a ha b hb) _
    · simp [prEvent_eq_zero_of_not_mem_support _ hb]
  · simp [prEvent_eq_zero_of_not_mem_support _ ha]

namespace Coverage

attribute [local irreducible] allPositions

variable {sk : SecretKey} {signed : List Bytes} {s : OwnedCache Owner hashSpec} {w : ℝ≥0∞}

/-! ## The digest points of the adversary -/

/-- The number of logged digest points with a non-honest owner. -/
def otherDigests (S : Node) (s : OwnedCache Owner hashSpec) : ℕ :=
  s.log.countP fun e => !Owner.honest e.1 && isRole S .D e.2

theorem otherDigests_le_otherCount (S : Node) (s : OwnedCache Owner hashSpec) :
    otherDigests S s ≤ otherCount Owner.honest s :=
  List.countP_mono_left fun e _ h => by
    simp only [Bool.and_eq_true] at h
    exact h.1

theorem otherDigests_record (S : Node) (o : Owner) (p : Point) (u : p.Out) :
    otherDigests S (s.record o p u) =
      otherDigests S s + if (!Owner.honest o && isRole S .D p) = true then 1 else 0 := by
  change List.countP _ ((o, p) :: s.log) = _
  rw [List.countP_cons, otherDigests]

/-- A longer log has at least as many digest points with a non-honest owner. -/
theorem otherDigests_mono (S : Node) {s s' : OwnedCache Owner hashSpec} (h : s.log <:+ s'.log) :
    otherDigests S s ≤ otherDigests S s' :=
  h.sublist.countP_le

/-- Entries with honest owners add no digest point with a non-honest owner. -/
theorem otherDigests_of_honest (S : Node) {s s' : OwnedCache Owner hashSpec}
    {ext : List (Owner × Point)} (hlog : s'.log = ext ++ s.log)
    (hext : ∀ e ∈ ext, e.1.honest = true) : otherDigests S s' = otherDigests S s := by
  unfold otherDigests
  rw [hlog, List.countP_append, Nat.add_eq_right]
  refine List.countP_eq_zero.mpr fun e he => ?_
  simp [hext e he]

/-! ## One fresh answer -/

/-- **A fresh answer at a point that is no digest point does not raise the potential**: it adds
no live pair. -/
theorem guessPot_record_le (h : RegInv sk signed s) (o : Owner) {p : Point}
    (hp : s.cache p = none) (hD : ∀ R x, p ≠ dPt sk R x) (u : p.Out) :
    guessPot sk w signed (s.record o p u) ≤ guessPot sk w signed s := by
  classical
  have hs' : Sound (s.record o p u) := sound_record h.sound hp u
  have hlog : s.log <:+ (s.record o p u).log := List.suffix_cons _ _
  have hc : s.cache ≤ (s.record o p u).cache := QueryCache.le_cacheQuery _ hp
  by_cases hd' : Dirty sk (s.record o p u)
  · simp [guessPot, hd']
  have hd : ¬ Dirty sk s := fun hd => hd' (hd.mono hlog hc)
  have hn := pairs_record_le (· ∉ signed) h.sound hp u hd'
  have hno : ¬ ∃ R x, p = dPt sk R x ∧ LiveD (asDigest p u) := fun ⟨R, x, hpx, _⟩ => hD R x hpx
  rw [ite_eq_right hno, add_zero] at hn
  simp only [guessPot, hd', hd, ↓reduceIte]
  refine add_le_add ?_ (mul_le_mul_right (Nat.cast_le.mpr hn) w)
  by_cases hb : ∃ M ∈ signed, BadAt sk (s.record o p u) M
  · obtain ⟨M, hM, hbM⟩ := hb
    obtain ⟨r, hr⟩ := h.settled M hM
    rw [ite_eq_left (⟨M, hM, hbM.of_le hr h.sound hs' hlog hc⟩ : ∃ M ∈ signed, BadAt sk s M)]
    split <;> simp
  · rw [ite_eq_right hb]
    exact zero_le

/-- The potential of the accepted randomizers with the budget of the digest queries: `guessPot`,
and `w / 2^9` for every digest query that the adversary has left out of `q`. -/
noncomputable def guessCount (sk : SecretKey) (w : ℝ≥0∞) (q : ℕ) (signed : List Bytes)
    (s : OwnedCache Owner hashSpec) : ℝ≥0∞ :=
  guessPot sk w signed s + w * (1 / 2 ^ 9) * ((q - otherDigests sk.S s : ℕ) : ℝ≥0∞)

/-- **One hash query of the adversary** does not raise the expectation of `guessCount`: a fresh
answer at a digest point raises `guessPot` by at most `w / 2^9` in expectation and uses one unit
of the budget, and a fresh answer elsewhere raises nothing. -/
theorem guessCount_step_le (h : RegInv sk signed s) (p : Point) {q : ℕ}
    (hq : otherCount Owner.honest s < q) :
    ∑' z, Pr{let u ← (ownedRomImpl Owner hashSpec (.inr (.adversary, p))).run s}[u = z] *
        guessCount sk w q signed z.2 ≤ guessCount sk w q signed s := by
  cases hp : s.cache p with
  | some u => rw [ownedRomImpl_run_of_some _ hp, tsum_prEvent_pure_mul]
  | none =>
    have h1 := guessPot_step_le (w := w) h .adversary p
    rw [ownedRomImpl_run_of_none _ hp, tsum_prEvent_map_mul] at h1 ⊢
    dsimp only at h1 ⊢
    unfold guessCount
    by_cases hD : isRole sk.S .D p = true
    · have hcount : ∀ u : p.Out, otherDigests sk.S (s.record .adversary p u) =
          otherDigests sk.S s + 1 := fun u => by
        rw [otherDigests_record]
        simp [hD, Owner.honest]
      have hlt : otherDigests sk.S s < q := (otherDigests_le_otherCount _ _).trans_lt hq
      simp only [hcount, mul_add]
      rw [tsum_add, tsum_uniform_mul_const (spec := hashSpec) p]
      refine (add_le_add h1 le_rfl).trans (le_of_eq ?_)
      obtain ⟨k, hk⟩ : ∃ k, q - otherDigests sk.S s = k + 1 :=
        ⟨q - otherDigests sk.S s - 1, by omega⟩
      rw [show q - (otherDigests sk.S s + 1) = k by omega, hk, Nat.cast_add, Nat.cast_one,
        mul_add, mul_one, add_assoc, add_comm (w * (1 / 2 ^ 9))]
    · have hcount : ∀ u : p.Out, otherDigests sk.S (s.record .adversary p u) =
          otherDigests sk.S s := fun u => by
        rw [otherDigests_record]
        simp [hD]
      simp only [hcount, mul_add]
      rw [tsum_add, tsum_uniform_mul_const (spec := hashSpec) p]
      refine add_le_add ?_ le_rfl
      refine (tsum_le_tsum fun u => mul_le_mul_right (guessPot_record_le h _ hp
        (fun R x hpx => hD (by rw [hpx]; exact isRole_dPt R x)) u) _).trans
        (tsum_uniform_mul_const (spec := hashSpec) p _).le

/-! ## The adversary's stage -/

/-- **The expected potential at the end of the adversary's stage, with the count of the digest
queries.** The expectation of `guessCount` does not grow over the adversary's stage. This is
`ROM.Coverage.expected_guessPot_le` with the number of digest queries in place of the number of
all hash queries. -/
theorem expected_guessCount_le (hmode : sk.mode = .regular) {q : ℕ} (hw : w ≠ ⊤)
    (hwq : 1 / 2 ^ 160 ≤ 1 / 2 ^ 9 * w * (1 - ((q + 2 ^ 32 : ℕ) : ℝ≥0∞) / 2 ^ 160))
    {α : Type} (oa : OracleComp (gameSpec + signSpec) α) {n : ℕ}
    (hn : IsQueryBoundP oa (isHashQuery · = true) n) (h : RegInv sk signed s)
    (hq : otherCount Owner.honest s + n ≤ q) :
    ∑' z, Pr{let u ← advRun sk oa s}[u = z] *
        guessCount sk w q (signed ++ z.1.2.map (·.1)) z.2 ≤ guessCount sk w q signed s := by
  induction oa using OracleComp.inductionOn generalizing n signed s with
  | pure a =>
    have hp : advRun sk (pure a : OracleComp (gameSpec + signSpec) α) s = pure ((a, []), s) := by
      simp [advRun, runWithLoggedOracle_def]
    rw [hp, tsum_prEvent_pure_mul]
    simp
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hn
    obtain ⟨hpos, hk⟩ := hn
    rcases t with (m | p) | M
    · have hk' : ∀ u, IsQueryBoundP (k u) (isHashQuery · = true) n := fun u => hk u
      rw [advRun_ambient sk (.inl m) (.inl m) id (by simp [advTagImpl]), tsum_prEvent_bind_mul,
        ownedRomImpl_run_inl, tsum_prEvent_map_mul]
      exact (tsum_le_tsum fun u => mul_le_mul_right (ih _ (hk' u) h hq) _).trans
        (tsum_prEvent_mul_of_const_on_support _ fun _ _ => rfl).le
    · have hn0 : 0 < n := hpos.resolve_left (by simp [isHashQuery])
      have hk' : ∀ u, IsQueryBoundP (k u) (isHashQuery · = true) (n - 1) := fun u => hk u
      rw [advRun_ambient sk (.inr p) (.inr (.adversary, p)) id (by simp [advTagImpl]),
        tsum_prEvent_bind_mul]
      have hstep : ∑' z₁, Pr{let u ← (ownedRomImpl Owner hashSpec
          (.inr (.adversary, p))).run s}[u = z₁] *
            (∑' z, Pr{let u ← advRun sk (k (id z₁.1)) z₁.2}[u = z] *
              guessCount sk w q (signed ++ z.1.2.map (·.1)) z.2) ≤
          ∑' z₁, Pr{let u ← (ownedRomImpl Owner hashSpec (.inr (.adversary, p))).run s}[u = z₁] *
            guessCount sk w q signed z₁.2 := by
        refine tsum_le_tsum fun z₁ => ?_
        by_cases hz : z₁ ∈ support ((ownedRomImpl Owner hashSpec (.inr (.adversary, p))).run s)
        · refine mul_le_mul_right ?_ _
          rcases step_cases _ s hz with he | ⟨o, x, u, ht, hx, he⟩
          · refine ih _ (hk' _) (he ▸ h) ?_
            rw [he]
            omega
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj ht)
            refine ih _ (hk' _) ?_ ?_
            · rw [he]
              exact regInv_ext (ext := [(.adversary, p)]) h (sound_record h.sound hx u)
                (QueryCache.le_cacheQuery _ hx) rfl fun e he => by
                  rw [List.mem_singleton.mp he]
                  rfl
            · rw [he, otherCount_record]
              simp only [Owner.honest, Bool.false_eq_true, ↓reduceIte]
              omega
        · exact (mul_eq_zero_of_left (prEvent_eq_zero_of_not_mem_support _ hz) _).le.trans zero_le
      exact hstep.trans (guessCount_step_le h p (by omega))
    · have hk' : ∀ u, IsQueryBoundP (k u) (isHashQuery · = true) n := fun u => hk u
      rw [advRun_sign, tsum_prEvent_bind_mul]
      have hstep : ∑' z₁, Pr{let u ← (simulateQ (ownedRomImpl Owner hashSpec)
          (ownedSigningOracle sk M)).run s}[u = z₁] *
            (∑' z, Pr{let u ← (fun z' : (α × QueryLog signSpec) × OwnedCache Owner hashSpec =>
                ((z'.1.1, ⟨M, z₁.1⟩ :: z'.1.2), z'.2)) <$> advRun sk (k z₁.1) z₁.2}[u = z] *
              guessCount sk w q (signed ++ z.1.2.map (·.1)) z.2) ≤
          ∑' z₁, Pr{let u ← (simulateQ (ownedRomImpl Owner hashSpec)
            (ownedSigningOracle sk M)).run s}[u = z₁] *
            (guessPot sk w (signed ++ [M]) z₁.2 +
              w * (1 / 2 ^ 9) * ((q - otherDigests sk.S s : ℕ) : ℝ≥0∞)) := by
        refine tsum_le_tsum fun z₁ => ?_
        by_cases hz : z₁ ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
            (ownedSigningOracle sk M)).run s)
        · refine mul_le_mul_right ?_ _
          rw [tsum_prEvent_map_mul]
          have hc := otherCount_le_of_mem_support_run Owner.honest
            (isQueryBoundP_tagged_of_honest Owner.honest (o := .sign) rfl (signingOracle sk M))
            s hz
          obtain ⟨-, ext, hlog, hown⟩ :=
            tagged_run Owner.sign (signingOracle sk M) (a := z₁.1) (s' := z₁.2) hz
          have hcount : otherDigests sk.S z₁.2 = otherDigests sk.S s :=
            otherDigests_of_honest sk.S hlog fun e he => by rw [(hown e he).1]; rfl
          have hih := ih _ (hk' z₁.1) (regInv_sign hmode h M hz) (by omega)
          unfold guessCount at hih
          rw [hcount] at hih
          refine le_trans (le_of_eq ?_) hih
          refine tsum_congr fun z => ?_
          simp [guessCount]
        · simp [prEvent_eq_zero_of_not_mem_support _ hz]
      refine hstep.trans ?_
      simp only [mul_add]
      rw [tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
      exact add_le_add (guessPot_sign_le hmode h M (by omega) hw hwq) le_rfl

/-- **A prepared randomizer is accepted, with the count of the digest queries.** From a state
without message-dependent points and with no entry of the adversary, for an adversary with at
most `q` hash queries and `m + (q + 2^32) = 2^160`: the probability that the stage ends in a
state that is not dirty, with a signed message whose accepted digest point has a non-honest
owner, is at most the expectation of `1 / m` times the number of digest points that the adversary
sampled. -/
theorem prEvent_badAt_le_tsum (hmode : sk.mode = .regular) {α : Type}
    (oa : OracleComp (gameSpec + signSpec) α) {q m : ℕ}
    (hn : IsQueryBoundP oa (isHashQuery · = true) q) (hm0 : m ≠ 0)
    (hN : m + (q + 2 ^ 32) = 2 ^ 160)
    (h : RegInv sk [] s) (hq : otherCount Owner.honest s = 0) (hp : pairs sk (· ∉ []) s = 0) :
    Pr{let z ← advRun sk oa s}[¬ Dirty sk z.2 ∧ ∃ M ∈ z.1.2.map (·.1), BadAt sk z.2 M] ≤
      ∑' z, Pr{let u ← advRun sk oa s}[u = z] *
        (1 / (m : ℝ≥0∞) * (otherDigests sk.S z.2 : ℕ)) := by
  classical
  have h29 : (2 : ℝ≥0∞) ^ 9 ≠ 0 := pow_ne_zero _ two_ne_zero
  have h29T : (2 : ℝ≥0∞) ^ 9 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hwq := Numerics.Num3.weight_le h29 h29T hm0 hN
  rw [Nat.cast_pow, Nat.cast_ofNat] at hwq
  have hw' : (2 : ℝ≥0∞) ^ 9 / m * (1 / 2 ^ 9) = 1 / (m : ℝ≥0∞) := by
    rw [mul_comm, Numerics.Num3.weight_cancel h29 h29T m]
  have hexp := expected_guessCount_le (w := 2 ^ 9 / m) (q := q) hmode
    (ENNReal.div_ne_top h29T (Nat.cast_ne_zero.mpr hm0)) hwq oa hn h (by rw [hq, zero_add])
  have h0 : guessPot sk (2 ^ 9 / m) [] s = 0 := by
    have hb : ¬ ∃ M ∈ ([] : List Bytes), BadAt sk s M := by simp
    unfold guessPot
    rw [hp, ite_eq_right hb]
    simp
  have hd0 : otherDigests sk.S s = 0 :=
    Nat.le_zero.mp ((otherDigests_le_otherCount _ _).trans hq.le)
  unfold guessCount at hexp
  rw [h0, zero_add, hd0, Nat.sub_zero, hw'] at hexp
  simp only [mul_add] at hexp
  rw [tsum_add] at hexp
  -- the budget that is left, and the budget that is used
  have hfin : ∑' z, Pr{let u ← advRun sk oa s}[u = z] *
      (1 / (m : ℝ≥0∞) * ((q - otherDigests sk.S z.2 : ℕ) : ℝ≥0∞)) ≠ ⊤ :=
    ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (by simp [Nat.cast_ne_zero.mpr hm0]) (ENNReal.natCast_ne_top q))
      (le_add_self.trans hexp)
  have hfull : 1 / (m : ℝ≥0∞) * (q : ℕ) ≤
      ∑' z, Pr{let u ← advRun sk oa s}[u = z] *
        (1 / (m : ℝ≥0∞) * ((q - otherDigests sk.S z.2 : ℕ) : ℝ≥0∞)) +
      ∑' z, Pr{let u ← advRun sk oa s}[u = z] *
        (1 / (m : ℝ≥0∞) * (otherDigests sk.S z.2 : ℕ)) := by
    rw [← tsum_add]
    refine le_trans (le_of_eq ?_) (tsum_le_tsum fun z => (?_ : Pr{let u ← advRun sk oa s}[u = z] *
      (1 / (m : ℝ≥0∞) * (q : ℕ)) ≤ _))
    · rw [ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
    · rw [← mul_add, ← mul_add, ← Nat.cast_add]
      exact mul_le_mul_right (mul_le_mul_right (Nat.cast_le.mpr (by omega)) _) _
  have hcost : ∀ z : (α × QueryLog signSpec) × OwnedCache Owner hashSpec,
      (¬ Dirty sk z.2 ∧ ∃ M ∈ z.1.2.map (·.1), BadAt sk z.2 M) →
        1 ≤ guessPot sk (2 ^ 9 / m) ([] ++ z.1.2.map (·.1)) z.2 := by
    intro z hz
    rw [List.nil_append]
    unfold guessPot
    rw [ite_eq_right hz.1, ite_eq_left hz.2]
    exact le_self_add
  refine (prEvent_le_tsum_prEvent_mul_cost _ _ _ hcost).trans ?_
  refine ENNReal.le_of_add_le_add_right hfin ?_
  rw [add_comm (∑' z, Pr{let u ← advRun sk oa s}[u = z] *
    (1 / (m : ℝ≥0∞) * (otherDigests sk.S z.2 : ℕ)))]
  exact hexp.trans hfull

end Coverage

/-! ## The run -/

section Run

open Coverage

attribute [local irreducible] allPositions

variable {A : Adversary} {q qs : ℕ}
  {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}

/-- **The accepted randomizers on the rest of the run, with the count of the digest queries.**
From a state at the end of the phase before the adversary of a regular key: the probability that
the run ends in a state that is not dirty, with a signed message whose accepted digest point has
a non-honest owner, is at most the expectation of `1 / m` times the number of digest points with
a non-honest owner in the final state. -/
theorem prEvent_suffix_badAt_le_tsum (hA : A.QueryBound q qs) {m : ℕ} (hm0 : m ≠ 0)
    (hN : m + (q + 2 ^ 32) = 2 ^ 160) (hy : y ∈ support (directPrefix .regular)) :
    Pr{let z ← directSuffix A y}[
        ¬ Dirty z.1.sk z.2 ∧ ∃ M ∈ z.1.signed.map (·.1), BadAt z.1.sk z.2 M] ≤
      ∑' z, Pr{let u ← directSuffix A y}[u = z] *
        (1 / (m : ℝ≥0∞) * (otherDigests y.1.2.2.S z.2 : ℕ)) := by
  obtain ⟨hmode, -, hinv, hcount, hpairs⟩ := regInv_prefix hy
  have hsplit : directSuffix A y =
      advRun y.1.2.2 (A.main y.1.2.2.publicKey.encode) y.2 >>= fun a =>
        (simulateQ (ownedRomImpl Owner hashSpec) (do
          let valid ← tagged .verify
            (verify Hashes.oracle y.1.2.2.publicKey.encode a.1.1.1 a.1.1.2)
          return ({ K := y.1.1, S := y.1.2.1, sk := y.1.2.2, M := a.1.1.1, sig := a.1.1.2,
                    signed := a.1.2, valid } : Transcript))).run a.2 := by
    unfold directSuffix instrumentedSuffix advRun
    simp [simulateQ_bind, StateT.run_bind]
  rw [hsplit]
  -- the event of the final state is the event at the end of the adversary's stage
  refine (prEvent_bind_le_prefix _ _ _ (fun a => ¬ Dirty y.1.2.2 a.2 ∧
    ∃ M ∈ a.1.2.map (·.1), BadAt y.1.2.2 a.2 M) fun a ha b hb hE => ?_).trans ?_
  · have hinva := regInv_advRun hmode _ hinv a ha
    rw [List.nil_append] at hinva
    have hsb : Sound b.2 := sound_of_mem_support_run _ hinva.sound hb
    obtain ⟨hlog, hle⟩ := le_of_mem_support_run _ hb
    have hb' := mem_support_of_mem_support_simulateQ_run _ _ _ hb
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hb'
    obtain ⟨_, -, hb'⟩ := hb'
    rw [hb'] at hE
    obtain ⟨hclean, M, hM, hbad⟩ := hE
    obtain ⟨r, hr⟩ := hinva.settled M hM
    exact ⟨fun hd => hclean (hd.mono hlog hle), M, hM, hbad.of_le hr hinva.sound hsb hlog hle⟩
  -- the count of the digest queries grows over the final verification
  refine (prEvent_badAt_le_tsum hmode (A.main y.1.2.2.publicKey.encode)
    (isQueryBoundP_main hA _) hm0 hN hinv hcount hpairs).trans ?_
  exact tsum_prEvent_le_bind _ _ _ _ fun a _ b hb => mul_le_mul_right (Nat.cast_le.mpr
    (otherDigests_mono _ (le_of_mem_support_run _ hb).1)) _

/-- **One budget for the targets and the digest queries.** In the rest of a run of the direct
finish for an adversary of cost at most `q`: the fresh samples of non-honest owners at points
that are not message-dependent, and the digest points with a non-honest owner, are together at
most `q`. -/
theorem count_regular_le (hA : A.QueryBound q qs) {mode : Mode}
    (hy : y ∈ support (directPrefix mode))
    {z : Transcript × OwnedCache Owner hashSpec} (hz : z ∈ support (directSuffix A y)) :
    freshClassCount Owner.honest (fun t => !isMsgPoint y.1.2.2.S t) y.2 z.2 +
      otherDigests y.1.2.2.S z.2 ≤ q := by
  have hq : otherCount Owner.honest z.2 ≤ q := by
    have h := otherCount_le_of_mem_support_run Owner.honest
      (isQueryBoundP_instrumentedSuffix hA (fun _ => pure ()) y.1) y.2 hz
    rwa [(directPrefix_facts hy).count, zero_add] at h
  refine (add_le_add (freshClassCount_le Owner.honest _ y.2 z.2) le_rfl).trans
    ((countP_add_countP_le z.2.log _ _ (fun e => !Owner.honest e.1) (fun e _ h => ?_)
      (fun e _ h => ?_) fun e _ h h' => ?_).trans hq)
  · simp only [Bool.and_eq_true] at h
    exact h.1
  · simp only [Bool.and_eq_true] at h
    exact h.1
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h h'
    rw [isMsgPoint_of_isRole h'.2 rfl] at h
    exact absurd h.2 (by simp)

/-- **The target hits and the accepted randomizers of a regular key, on one budget.** For an
adversary of cost at most `q` with `q + 2^32 < 2^160`, in the run of the direct finish of a
regular key: the probability that the adversary's output shows a collision of F, H or T, a
digit-hash collision or the preimage of a derived sibling, or that the run ends in a state that
is not dirty with a signed message whose accepted digest point has a non-honest owner, is at
most `q / (2^160 - (q + 2^32))`. A query to the digest D is charged for the live pair that it may
add, and every query at a point that is not message-dependent for the target of its point. -/
theorem prEvent_targetWin_or_badAt_le (hA : A.QueryBound q qs) (hlt : q + 2 ^ 32 < 2 ^ 160) :
    Pr{let z ← directRun .regular A}[
        (CollisionWin z ∨ ResidualWin .digitCollision z ∨ ResidualWin .siblingPreimage z) ∨
          (¬ Dirty z.1.sk z.2 ∧ ∃ M ∈ z.1.signed.map (·.1), BadAt z.1.sk z.2 M)] ≤
      guessBound q := by
  refine prEvent_directRun_le_of_suffix fun y hy => ?_
  have hp := directPrefix_facts hy
  have hm0 : 2 ^ 160 - (q + 2 ^ 32) ≠ 0 := Nat.sub_ne_zero_of_lt hlt
  have hN : 2 ^ 160 - (q + 2 ^ 32) + (q + 2 ^ 32) = 2 ^ 160 := Nat.sub_add_cancel hlt.le
  -- the target hits
  have hF := (credit_freshHit (honest := Owner.honest)
    (cls := fun t => !isMsgPoint y.1.2.2.S t) (ε := 1 / 2 ^ 160)
    (hit := Shared.JointHit y.1.2.2 y.2) (Shared.prEvent_jointHit_le _ _)
    (fun t u h => by simp [h.1]) y.2).prEvent_le
      (instrumentedSuffix A (fun _ => pure ()) y.1) y.2 (not_freshBad_self hp.logged)
  -- the accepted randomizers
  have hG := prEvent_suffix_badAt_le_tsum hA hm0 hN hy
  have hle : (1 : ℝ≥0∞) / 2 ^ 160 ≤ 1 / ((2 ^ 160 - (q + 2 ^ 32) : ℕ) : ℝ≥0∞) := by
    refine ENNReal.div_le_div_left ?_ 1
    have h : ((2 ^ 160 - (q + 2 ^ 32) : ℕ) : ℝ≥0∞) ≤ ((2 ^ 160 : ℕ) : ℝ≥0∞) :=
      Nat.cast_le.mpr (Nat.sub_le _ _)
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  calc _ ≤ Pr{let z ← directSuffix A y}[
          FreshBad Owner.honest y.2 (Shared.JointHit y.1.2.2 y.2) z.2 ∨
            (¬ Dirty z.1.sk z.2 ∧ ∃ M ∈ z.1.signed.map (·.1), BadAt z.1.sk z.2 M)] :=
        prEvent_mono_of_support _ _ _ fun z hz hE =>
          hE.imp (fun h => .inr (Shared.freshHit_of_targetWin hy hz h)) id
    _ ≤ _ := (prEvent_or_le _ _ _).trans (add_le_add hF hG)
    _ = ∑' z, Pr{let u ← directSuffix A y}[u = z] *
          (1 / 2 ^ 160 * (freshClassCount Owner.honest (fun t => !isMsgPoint y.1.2.2.S t) y.2
              z.2 : ℕ) +
            1 / ((2 ^ 160 - (q + 2 ^ 32) : ℕ) : ℝ≥0∞) * (otherDigests y.1.2.2.S z.2 : ℕ)) := by
        rw [← tsum_add]
        exact tsum_congr fun z => (mul_add _ _ _).symm
    _ ≤ guessBound q := tsum_prEvent_mul_le_of_forall_mem_support _ fun z hz => by
        refine (add_le_add (mul_le_mul_left hle _) le_rfl).trans ?_
        rw [← mul_add, ← Nat.cast_add, guessBound, one_div, mul_comm, ← div_eq_mul_inv]
        exact ENNReal.div_le_div_right (Nat.cast_le.mpr (count_regular_le hA hy hz)) _

end Run

end ROM
