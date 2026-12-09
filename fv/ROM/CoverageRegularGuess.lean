import ROM.CoverageRegularInv

/-!
# A prepared randomizer is accepted by a regular signer

The probability that the accepted candidate of a signed message has a digest point that the
adversary sampled, in the run of a regular key.

Plan: `fv/plans/proof-coverage.md` (B3, regular keys).

`guessPot sk w signed s` is the potential: zero in a dirty state, and otherwise 1 if some signed
message has a bad accepted candidate (`BadAt`), plus `w` for every live pair of an unsigned
message. One step of the argument is one query of the adversary or one whole signing query.

- A query of the adversary adds at most one live pair, with probability at most `2^-9`
  (`guessPot_step_le`).
- A signing query for a new message `M` with `ℓ` live pairs removes them from the potential and
  accepts one of them with probability at most `ℓ * w` (`guessPot_sign_le`, from
  `prEvent_search_le`). A signing query for a signed message changes nothing.

With `w = 2^9 / (2^160 - (q + 2^32))` the factors `2^9` cancel (`expected_guessPot_le`,
`prEvent_badAt_le`): the bound is `q / (2^160 - (q + 2^32))`. The term `q + 2^32` bounds the
randomizers whose first stage is already known for one message: those of the adversary and those
of the search itself.
-/

open OracleSpec OracleComp ENNReal

namespace ROM

open Surface Surface.Spec Surface.Oracle Surface.Games Bonsai Bonsai.Coverage

namespace Coverage

attribute [local irreducible] allPositions

variable {sk : SecretKey} {signed : List Bytes} {s s' : OwnedCache Owner hashSpec} {w : ℝ≥0∞}

open Classical in
/-- The potential of a state at a signing boundary. -/
noncomputable def guessPot (sk : SecretKey) (w : ℝ≥0∞) (signed : List Bytes)
    (s : OwnedCache Owner hashSpec) : ℝ≥0∞ :=
  if Dirty sk s then 0
  else (if ∃ M ∈ signed, BadAt sk s M then 1 else 0) + w * pairs sk (· ∉ signed) s

/-! ## A query of the adversary -/

/-- The answer at a point is a live digest at a digest point with probability at most `2^-9`. -/
theorem prEvent_live_digest_le (sk : SecretKey) (p : Point) :
    Pr{let u ← ($ᵗ p.Out : ProbComp p.Out)}[∃ R x, p = dPt sk R x ∧ LiveD (asDigest p u)] ≤
      1 / 2 ^ 9 := by
  by_cases h : ∃ R x, p = dPt sk R x
  · obtain ⟨R, x, rfl⟩ := h
    refine (prEvent_mono _ _ (fun u => LiveD (asDigest (dPt sk R x) u)) fun u hu => ?_).trans
      prEvent_liveD.le
    obtain ⟨_, _, _, h⟩ := hu
    exact h
  · refine (prEvent_eq_zero_of_forall_mem_support _ _ fun u _ hu => h ?_).le.trans zero_le
    obtain ⟨R, x, hp, -⟩ := hu
    exact ⟨R, x, hp⟩

/-- **One query outside the signing oracle** raises the expected potential by at most `w * 2^-9`. -/
theorem guessPot_step_le (h : RegInv sk signed s) (o : Owner) (p : Point) :
    ∑' z, Pr{let u ← (ownedRomImpl Owner hashSpec (.inr (o, p))).run s}[u = z] *
        guessPot sk w signed z.2 ≤ guessPot sk w signed s + w * (1 / 2 ^ 9) := by
  classical
  cases hp : s.cache p with
  | some u =>
    rw [ownedRomImpl_run_of_some o hp, tsum_prEvent_pure_mul]
    exact le_self_add
  | none =>
    rw [ownedRomImpl_run_of_none o hp, tsum_prEvent_map_mul]
    dsimp only
    have hout : ∀ u : p.Out, guessPot sk w signed (s.record o p u) ≤ guessPot sk w signed s +
        w * (if ∃ R x, p = dPt sk R x ∧ LiveD (asDigest p u) then 1 else 0) := by
      intro u
      have hs' : Sound (s.record o p u) := sound_record h.sound hp u
      have hlog : s.log <:+ (s.record o p u).log := List.suffix_cons _ _
      have hc : s.cache ≤ (s.record o p u).cache := QueryCache.le_cacheQuery _ hp
      by_cases hd' : Dirty sk (s.record o p u)
      · simp [guessPot, hd']
      have hd : ¬ Dirty sk s := fun hd => hd' (hd.mono hlog hc)
      have hn := pairs_record_le (· ∉ signed) h.sound hp u hd'
      simp only [guessPot, hd', hd, ↓reduceIte]
      rw [add_assoc, ← mul_add]
      refine add_le_add ?_ (mul_le_mul_right ?_ w)
      · by_cases hb : ∃ M ∈ signed, BadAt sk (s.record o p u) M
        · obtain ⟨M, hM, hbM⟩ := hb
          obtain ⟨r, hr⟩ := h.settled M hM
          rw [ite_eq_left (⟨M, hM, hbM.of_le hr h.sound hs' hlog hc⟩ :
            ∃ M ∈ signed, BadAt sk s M)]
          split <;> simp
        · rw [ite_eq_right hb]
          exact zero_le
      · refine (Nat.cast_le.mpr hn).trans (le_of_eq ?_)
        push_cast
        rfl
    refine (tsum_le_tsum fun u => mul_le_mul_right (hout u) _).trans ?_
    simp only [mul_add]
    rw [tsum_add]
    refine add_le_add (tsum_uniform_mul_const (spec := hashSpec) p _).le ?_
    calc ∑' u, Pr{let y ← ($ᵗ p.Out : ProbComp p.Out)}[y = u] *
          (w * (if ∃ R x, p = dPt sk R x ∧ LiveD (asDigest p u) then 1 else 0))
        = w * Pr{let u ← ($ᵗ p.Out : ProbComp p.Out)}[
            ∃ R x, p = dPt sk R x ∧ LiveD (asDigest p u)] := by
          rw [prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun u => by split <;> simp [mul_comm]
      _ ≤ w * (1 / 2 ^ 9) := mul_le_mul_right (prEvent_live_digest_le sk p) w

/-! ## A signing query -/

/-- An event after a bind that implies an event of the prefix. -/
theorem prEvent_bind_le_prefix {α β : Type} (mx : ProbComp α) (f : α → ProbComp β) (E : β → Prop)
    (P : α → Prop) (h : ∀ a ∈ support mx, ∀ b ∈ support (f a), E b → P a) :
    Pr{let y ← mx >>= f}[E y] ≤ Pr{let a ← mx}[P a] := by
  classical
  rw [prEvent_bind_eq_tsum, prEvent_eq_tsum_ite]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support mx
  · by_cases hP : P a
    · simp only [hP, ↓reduceIte]
      exact mul_le_of_le_one_right' (prEvent_le_one _)
    · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun b hb hE => hP (h a ha b hb hE)]
      simp
  · simp [prEvent_eq_zero_of_not_mem_support mx ha]

/-- The signing oracle is the randomizer search followed by the rest of signing. -/
theorem exists_sign_cont (sk : SecretKey) (M : Bytes) :
    ∃ cont, ownedSigningOracle sk M =
      tagged .sign (findRandomizer Hashes.oracle sk M) >>= cont := by
  have h : ownedSigningOracle sk M =
      tagged .sign ((·.map Signature.encode) <$> sign Hashes.oracle sk M) := by
    simp [ownedSigningOracle, signingOracle]
  rw [h]
  unfold sign signDetail tagged
  simp only [map_bind, bind_assoc, simulateQ_bind]
  exact ⟨_, rfl⟩

/-- **A new message accepts a prepared randomizer** with probability at most `w` times the number
of its live pairs, in a run that does not become dirty. -/
theorem prEvent_sign_bad_le (hmode : sk.mode = .regular) (h : RegInv sk signed s)
    (hclean : ¬ Dirty sk s) {M : Bytes} (hM : M ∉ signed) {q : ℕ}
    (hq : otherCount Owner.honest s ≤ q) (hw : w ≠ ⊤)
    (hwq : 1 / 2 ^ 160 ≤ 1 / 2 ^ 9 * w * (1 - ((q + 2 ^ 32 : ℕ) : ℝ≥0∞) / 2 ^ 160)) :
    Pr{let z ← (simulateQ (ownedRomImpl Owner hashSpec) (ownedSigningOracle sk M)).run s}[
        ¬ Dirty sk z.2 ∧ BadAt sk z.2 M] ≤ w * pairs sk (· = M) s := by
  obtain ⟨L, hLcard, hL⟩ := exists_live_set (sk := sk) h.sound M
  obtain ⟨T, hTcard, hT⟩ := exists_known_set h hM
  -- the search starts from a state of `SearchInv`
  have hfresh : ∀ c, getY sk s M c = none := fun c => by
    by_contra hne
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨o, ho⟩ := h.sound.covered (randAt sk M c) (Option.isSome_iff_exists.mpr ⟨y, hy⟩)
    cases hon : o.honest with
    | false => exact hclean (.inl ⟨o, _, ho, hon⟩)
    | true =>
      have hm : isMsgPoint sk.S (randAt sk M c) = true :=
        isMsgPoint_of_randMsg (M := M) (by simp [randMsg, decode_randAt])
      obtain rfl := h.signOnly _ _ ho hon hm
      obtain ⟨M', hM', c', y', x', d', -, -, hp | hp | hp⟩ := h.prov _ ho hm
      · exact hM ((randAt_inj hp).1 ▸ hM')
      · exact randAt_ne_iPt M M' c _ hp
      · exact randAt_ne_dPt M c _ _ hp
  have hinv : SearchInv sk M L (q + 2 ^ 32) (2 ^ 32) 0 s :=
    ⟨h.sound, le_rfl, fun j _ => hfresh _, ⟨T, Nat.add_le_add_right (hTcard.trans hq) _, hT⟩,
      fun R hR x d hx hd hl => hR (hL R x d hx hd hl)⟩
  have hK : (L.card : ℝ≥0∞) / 2 ^ 160 ≤
      1 / 2 ^ 9 * (w * L.card) * (1 - ((q + 2 ^ 32 : ℕ) : ℝ≥0∞) / 2 ^ 160) := by
    calc (L.card : ℝ≥0∞) / 2 ^ 160 = L.card * (1 / 2 ^ 160) := (mul_one_div _ _).symm
      _ ≤ L.card * (1 / 2 ^ 9 * w * (1 - ((q + 2 ^ 32 : ℕ) : ℝ≥0∞) / 2 ^ 160)) :=
          mul_le_mul_right hwq _
      _ = _ := by ring
  have hsearch := prEvent_search_le (c := 0) (fuel := 2 ^ 32) hmode
    (ENNReal.mul_ne_top hw (ENNReal.natCast_ne_top _)) hK hinv
  refine le_trans ?_ (hsearch.trans (mul_le_mul_right (Nat.cast_le.mpr hLcard) w))
  obtain ⟨cont, hcont⟩ := exists_sign_cont sk M
  rw [hcont, simulateQ_bind, StateT.run_bind]
  have hfind : searchFrom (randomizerCandidate signH sk M) (2 ^ 32) 0 =
      simulateQ (ownedRomImpl Owner hashSpec)
        (tagged .sign (findRandomizer Hashes.oracle sk M)) :=
    (simulateQ_ownedRomImpl_tagged (natural_findRandomizer sk M) .sign).symm
  rw [hfind]
  refine prEvent_bind_le_prefix _ _ _ (EndsIn sk L) fun a ha b hb hE => ?_
  -- the state at the end of the search
  have hs₁ : Sound a.2 := sound_of_mem_support_run _ h.sound ha
  have hsb : Sound b.2 := sound_of_mem_support_run _ hs₁ hb
  have hle₁ := (le_of_mem_support_run _ ha).2
  obtain ⟨hlog₂, hle₂⟩ := le_of_mem_support_run _ hb
  obtain ⟨hrun, ext, hlog, hown⟩ := tagged_run Owner.sign _ (a := a.1) (s' := a.2) ha
  have hset : Settled sk a.2 M a.1 :=
    settled_of_ofCache hmode ((natural_findRandomizer sk M).ofCache_of_mem_support_run hrun)
  have hclean₁ : ¬ Dirty sk a.2 := fun hd => hE.1 (hd.mono hlog₂ hle₂)
  obtain ⟨c, y, x, d, hc, hf, hl, o, ho, hon⟩ := hE.2.of_le hset hs₁ hsb hlog₂ hle₂
  refine ⟨hclean₁, ?_⟩
  rcases hset with ⟨c₀, y₀, x₀, d₀, hr, hc₀, hf₀, hl₀⟩ | ⟨-, hdead⟩
  · obtain rfl := First.unique hc hf hl hc₀ hf₀ hl₀
    obtain ⟨rfl, rfl, rfl⟩ := hc.eq hc₀
    refine ⟨c, first20 y, d, hr, ?_⟩
    have hD : (o, dPt sk (first20 y) x) ∈ s.log := by
      rw [hlog] at ho
      refine (List.mem_append.mp ho).resolve_left fun he => ?_
      rw [show o = Owner.sign from (hown _ he).1] at hon
      cases hon
    cases hI : getI sk s (first20 y) M with
    | none =>
      exact absurd (dirty_of_newer hs₁ hlog hc.2.1 hc.2.2 hD hI h.sound.logged) hclean₁
    | some x' =>
      obtain rfl : x = x' := Option.some.inj (hc.2.1.symm.trans (hle₁ hI))
      exact hL _ x d hI (cache_eq_of_le h.sound.logged hle₁ hD hc.2.2) hl
  · obtain ⟨y', x', d', hc', hl'⟩ := hdead c
    exact absurd ((hc.eq hc').2.2 ▸ hl) hl'

/-- **One signing query** does not raise the expected potential. -/
theorem guessPot_sign_le (hmode : sk.mode = .regular) (h : RegInv sk signed s) (M : Bytes) {q : ℕ}
    (hq : otherCount Owner.honest s ≤ q) (hw : w ≠ ⊤)
    (hwq : 1 / 2 ^ 160 ≤ 1 / 2 ^ 9 * w * (1 - ((q + 2 ^ 32 : ℕ) : ℝ≥0∞) / 2 ^ 160)) :
    ∑' z, Pr{let u ← (simulateQ (ownedRomImpl Owner hashSpec)
        (ownedSigningOracle sk M)).run s}[u = z] * guessPot sk w (signed ++ [M]) z.2 ≤
      guessPot sk w signed s := by
  classical
  set mx := (simulateQ (ownedRomImpl Owner hashSpec) (ownedSigningOracle sk M)).run s with hmx
  by_cases hd : Dirty sk s
  · refine (tsum_prEvent_mul_le_of_forall_mem_support mx (c := 0) fun z hz => ?_).trans zero_le
    obtain ⟨h1, h2⟩ := le_of_mem_support_run _ hz
    simp [guessPot, hd.mono h1 h2]
  -- one outcome
  have hout : ∀ z ∈ support mx, guessPot sk w (signed ++ [M]) z.2 ≤
      ((if ∃ M ∈ signed, BadAt sk s M then 1 else 0) + w * pairs sk (· ∉ signed ++ [M]) s) +
        (if M ∉ signed ∧ ¬ Dirty sk z.2 ∧ BadAt sk z.2 M then 1 else 0) := by
    intro z hz
    by_cases hd' : Dirty sk z.2
    · simp [guessPot, hd']
    have h' := regInv_sign hmode h M hz
    obtain ⟨hlog', hle⟩ := le_of_mem_support_run _ hz
    obtain ⟨-, ext, hlog, hown⟩ :=
      tagged_run Owner.sign (signingOracle sk M) (a := z.1) (s' := z.2) hz
    have hn := pairs_sign_le h.sound h' hlog hle (fun e he => (hown e he).1) hd'
    simp only [guessPot, hd', ↓reduceIte]
    rw [add_right_comm]
    refine add_le_add ?_ (mul_le_mul_right (Nat.cast_le.mpr hn) w)
    by_cases hb : ∃ M' ∈ signed ++ [M], BadAt sk z.2 M'
    · rw [ite_eq_left hb]
      obtain ⟨M', hM', hbM⟩ := hb
      by_cases hold : M' ∈ signed
      · obtain ⟨r, hr⟩ := h.settled M' hold
        rw [ite_eq_left (⟨M', hold, hbM.of_le hr h.sound h'.sound hlog' hle⟩ :
          ∃ M ∈ signed, BadAt sk s M)]
        exact le_self_add
      · obtain rfl : M' = M :=
          List.mem_singleton.mp ((List.mem_append.mp hM').resolve_left hold)
        rw [ite_eq_left (show M' ∉ signed ∧ ¬ False ∧ BadAt sk z.2 M' from
          ⟨hold, not_false, hbM⟩)]
        exact le_add_self
    · rw [ite_eq_right hb]
      exact zero_le
  refine (tsum_le_tsum fun z => ?_ : _ ≤ ∑' z, Pr{let u ← mx}[u = z] *
    (((if ∃ M ∈ signed, BadAt sk s M then 1 else 0) + w * pairs sk (· ∉ signed ++ [M]) s) +
      (if M ∉ signed ∧ ¬ Dirty sk z.2 ∧ BadAt sk z.2 M then 1 else 0))).trans ?_
  · by_cases hz : z ∈ support mx
    · exact mul_le_mul_right (hout z hz) _
    · simp [prEvent_eq_zero_of_not_mem_support mx hz]
  simp only [mul_add _ (_ + _) (ite _ _ _)]
  rw [tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
  have hind : ∑' z, Pr{let u ← mx}[u = z] *
      (if M ∉ signed ∧ ¬ Dirty sk z.2 ∧ BadAt sk z.2 M then 1 else 0) =
        Pr{let z ← mx}[M ∉ signed ∧ ¬ Dirty sk z.2 ∧ BadAt sk z.2 M] := by
    rw [prEvent_eq_tsum_ite]
    exact tsum_congr fun z => by split <;> simp
  rw [hind]
  simp only [guessPot, hd, ↓reduceIte]
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  by_cases hM : M ∈ signed
  · have h0 : Pr{let z ← mx}[M ∉ signed ∧ ¬ Dirty sk z.2 ∧ BadAt sk z.2 M] = 0 :=
      prEvent_eq_zero_of_forall_mem_support _ _ fun z _ hz => hz.1 hM
    rw [h0, add_zero]
    refine mul_le_mul_right (Nat.cast_le.mpr (List.countP_mono_left fun e _ he => ?_)) w
    rw [decide_eq_true_eq] at he ⊢
    obtain ⟨R, M', x, d, hp, hM', hr⟩ := he
    exact ⟨R, M', x, d, hp, fun hm => hM' (List.mem_append_left _ hm), hr⟩
  · have h1 := prEvent_sign_bad_le hmode h hd hM hq hw hwq
    calc w * pairs sk (· ∉ signed ++ [M]) s +
          Pr{let z ← mx}[M ∉ signed ∧ ¬ Dirty sk z.2 ∧ BadAt sk z.2 M]
        ≤ w * pairs sk (· ∉ signed ++ [M]) s + w * pairs sk (· = M) s :=
          add_le_add le_rfl ((prEvent_mono _ _ _ fun z hz => hz.2).trans h1)
      _ = w * ((pairs sk (· = M) s + pairs sk (· ∉ signed ++ [M]) s : ℕ) : ℝ≥0∞) := by
          rw [← mul_add, add_comm]
          push_cast
          rfl
      _ ≤ _ := mul_le_mul_right (Nat.cast_le.mpr (pairs_add_le hM s)) w

/-! ## The adversary's stage -/

/-- The adversary's stage against the random oracle with owners. -/
noncomputable abbrev advRun (sk : SecretKey) {α : Type} (oa : OracleComp (gameSpec + signSpec) α)
    (s : OwnedCache Owner hashSpec) :
    ProbComp ((α × QueryLog signSpec) × OwnedCache Owner hashSpec) :=
  (simulateQ (ownedRomImpl Owner hashSpec)
    (runWithLoggedOracle (ownedSigningOracle sk) (simulateQ advTagImpl oa))).run s

/-- An ambient query of the adversary, then the rest. -/
theorem advRun_ambient (sk : SecretKey) {α : Type} (t : gameSpec.Domain) (t' : ownedGameSpec.Domain)
    (cast : ownedGameSpec.Range t' → gameSpec.Range t)
    (ht : advTagImpl (.inl t) = cast <$> liftM ((ownedGameSpec + signSpec).query (.inl t')))
    (k : gameSpec.Range t → OracleComp (gameSpec + signSpec) α) (s : OwnedCache Owner hashSpec) :
    advRun sk (liftM ((gameSpec + signSpec).query (.inl t)) >>= k) s =
      (ownedRomImpl Owner hashSpec t').run s >>= fun z => advRun sk (k (cast z.1)) z.2 := by
  unfold advRun
  rw [simulateQ_bind, simulateQ_spec_query, ht, runWithLoggedOracle_def, simulateQ_bind,
    simulateQ_map, simulateQ_spec_query]
  simp [QueryImpl.passthrough_add, runWithLoggedOracle_def]

/-- A signing query of the adversary, then the rest. -/
theorem advRun_sign (sk : SecretKey) {α : Type} (M : Bytes)
    (k : Option Bytes → OracleComp (gameSpec + signSpec) α) (s : OwnedCache Owner hashSpec) :
    advRun sk (liftM ((gameSpec + signSpec).query (.inr M)) >>= k) s =
      (simulateQ (ownedRomImpl Owner hashSpec) (ownedSigningOracle sk M)).run s >>= fun z =>
        (fun z' => ((z'.1.1, ⟨M, z.1⟩ :: z'.1.2), z'.2)) <$> advRun sk (k z.1) z.2 := by
  unfold advRun
  rw [simulateQ_bind, simulateQ_spec_query,
    show advTagImpl (.inr M) = liftM ((ownedGameSpec + signSpec).query (.inr M)) from rfl,
    runWithLoggedOracle_def, simulateQ_bind, simulateQ_spec_query]
  simp [QueryImpl.passthrough_add, runWithLoggedOracle_def]

/-- **The expected potential at the end of the adversary's stage**, for an adversary with at most
`n` hash queries left. -/
theorem expected_guessPot_le (hmode : sk.mode = .regular) {q : ℕ} (hw : w ≠ ⊤)
    (hwq : 1 / 2 ^ 160 ≤ 1 / 2 ^ 9 * w * (1 - ((q + 2 ^ 32 : ℕ) : ℝ≥0∞) / 2 ^ 160))
    {α : Type} (oa : OracleComp (gameSpec + signSpec) α) {n : ℕ}
    (hn : IsQueryBoundP oa (isHashQuery · = true) n) (h : RegInv sk signed s)
    (hq : otherCount Owner.honest s + n ≤ q) :
    ∑' z, Pr{let u ← advRun sk oa s}[u = z] *
        guessPot sk w (signed ++ z.1.2.map (·.1)) z.2 ≤
      guessPot sk w signed s + n * (w * (1 / 2 ^ 9)) := by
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
              guessPot sk w (signed ++ z.1.2.map (·.1)) z.2) ≤
          ∑' z₁, Pr{let u ← (ownedRomImpl Owner hashSpec (.inr (.adversary, p))).run s}[u = z₁] *
            (guessPot sk w signed z₁.2 + ((n - 1 : ℕ) : ℝ≥0∞) * (w * (1 / 2 ^ 9))) := by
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
      refine hstep.trans ?_
      simp only [mul_add]
      rw [tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
      refine (add_le_add (guessPot_step_le h .adversary p) le_rfl).trans (le_of_eq ?_)
      rw [add_assoc]
      congr 1
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    · have hk' : ∀ u, IsQueryBoundP (k u) (isHashQuery · = true) n := fun u => hk u
      rw [advRun_sign, tsum_prEvent_bind_mul]
      have hstep : ∑' z₁, Pr{let u ← (simulateQ (ownedRomImpl Owner hashSpec)
          (ownedSigningOracle sk M)).run s}[u = z₁] *
            (∑' z, Pr{let u ← (fun z' : (α × QueryLog signSpec) × OwnedCache Owner hashSpec =>
                ((z'.1.1, ⟨M, z₁.1⟩ :: z'.1.2), z'.2)) <$> advRun sk (k z₁.1) z₁.2}[u = z] *
              guessPot sk w (signed ++ z.1.2.map (·.1)) z.2) ≤
          ∑' z₁, Pr{let u ← (simulateQ (ownedRomImpl Owner hashSpec)
            (ownedSigningOracle sk M)).run s}[u = z₁] *
            (guessPot sk w (signed ++ [M]) z₁.2 + (n : ℝ≥0∞) * (w * (1 / 2 ^ 9))) := by
        refine tsum_le_tsum fun z₁ => ?_
        by_cases hz : z₁ ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
            (ownedSigningOracle sk M)).run s)
        · refine mul_le_mul_right ?_ _
          rw [tsum_prEvent_map_mul]
          have hc := otherCount_le_of_mem_support_run Owner.honest
            (isQueryBoundP_tagged_of_honest Owner.honest (o := .sign) rfl (signingOracle sk M))
            s hz
          refine le_trans (le_of_eq ?_) (ih _ (hk' z₁.1) (regInv_sign hmode h M hz) (by omega))
          refine tsum_congr fun z => ?_
          simp
        · simp [prEvent_eq_zero_of_not_mem_support _ hz]
      refine hstep.trans ?_
      simp only [mul_add]
      rw [tsum_add, ENNReal.tsum_mul_right, tsum_prEvent_eq_one, one_mul]
      exact add_le_add (guessPot_sign_le hmode h M (by omega) hw hwq) le_rfl

/-- The bound on the guessed randomizers of a regular key. The subtraction is truncated, so the
bound is infinite for `q ≥ 2^160 - 2^32`. -/
noncomputable def guessBound (q : ℕ) : ℝ≥0∞ := q / ((2 ^ 160 - (q + 2 ^ 32) : ℕ) : ℝ≥0∞)

/-- The weight `a / m` cancels the probability `1 / a` and the factor `1 - τ / N`, for
`m + τ = N`. -/
theorem weight_cancel {a : ℝ≥0∞} (ha : a ≠ 0) (haT : a ≠ ⊤) (m : ℕ) :
    1 / a * (a / m) = 1 / (m : ℝ≥0∞) := by
  rw [one_div, ENNReal.div_eq_inv_mul, mul_left_comm, ENNReal.inv_mul_cancel ha haT, mul_one,
    one_div]

@[inherit_doc weight_cancel]
theorem weight_le {a : ℝ≥0∞} (ha : a ≠ 0) (haT : a ≠ ⊤) {m τ N : ℕ} (hm : m ≠ 0)
    (hN : m + τ = N) : 1 / (N : ℝ≥0∞) ≤ 1 / a * (a / m) * (1 - (τ : ℝ≥0∞) / N) := by
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNT : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hsub : (m : ℝ≥0∞) / N ≤ 1 - (τ : ℝ≥0∞) / N := by
    refine ENNReal.le_sub_of_add_le_right
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top τ) hN0) (le_of_eq ?_)
    rw [ENNReal.div_add_div_same, ← Nat.cast_add, hN]
    exact ENNReal.div_self hN0 hNT
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hsub _)
  rw [weight_cancel ha haT m, one_div, one_div, div_eq_mul_inv, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hm) (ENNReal.natCast_ne_top m), one_mul]

/-- `prEvent_badAt_le` with the denominator `m = 2^160 - (q + 2^32)` as a variable. -/
theorem prEvent_badAt_le_aux (hmode : sk.mode = .regular) {α : Type}
    (oa : OracleComp (gameSpec + signSpec) α) {q m : ℕ}
    (hn : IsQueryBoundP oa (isHashQuery · = true) q) (hm0 : m ≠ 0)
    (hN : m + (q + 2 ^ 32) = 2 ^ 160)
    (h : RegInv sk [] s) (hq : otherCount Owner.honest s = 0) (hp : pairs sk (· ∉ []) s = 0) :
    Pr{let z ← advRun sk oa s}[¬ Dirty sk z.2 ∧ ∃ M ∈ z.1.2.map (·.1), BadAt sk z.2 M] ≤
      q / (m : ℝ≥0∞) := by
  classical
  have h29 : (2 : ℝ≥0∞) ^ 9 ≠ 0 := pow_ne_zero _ two_ne_zero
  have h29T : (2 : ℝ≥0∞) ^ 9 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hwq := weight_le h29 h29T hm0 hN
  rw [Nat.cast_pow, Nat.cast_ofNat] at hwq
  have hexp := expected_guessPot_le (w := 2 ^ 9 / m) hmode
    (ENNReal.div_ne_top h29T (Nat.cast_ne_zero.mpr hm0)) hwq oa hn h (by rw [hq, zero_add])
  have h0 : guessPot sk (2 ^ 9 / m) [] s = 0 := by
    have hb : ¬ ∃ M ∈ ([] : List Bytes), BadAt sk s M := by simp
    unfold guessPot
    rw [hp, ite_eq_right hb]
    simp
  rw [h0, zero_add, mul_comm ((2 : ℝ≥0∞) ^ 9 / m), weight_cancel h29 h29T m, mul_one_div] at hexp
  have hcost : ∀ z : (α × QueryLog signSpec) × OwnedCache Owner hashSpec,
      (¬ Dirty sk z.2 ∧ ∃ M ∈ z.1.2.map (·.1), BadAt sk z.2 M) →
        1 ≤ guessPot sk (2 ^ 9 / m) ([] ++ z.1.2.map (·.1)) z.2 := by
    intro z hz
    rw [List.nil_append]
    unfold guessPot
    rw [ite_eq_right hz.1, ite_eq_left hz.2]
    exact le_self_add
  exact (prEvent_le_tsum_prEvent_mul_cost _ _ _ hcost).trans hexp

/-- **A prepared randomizer is accepted.** From a state without message-dependent points, with no
entry of the adversary, and for an adversary with at most `q` hash queries: the probability that
the stage ends in a state that is not dirty, with a signed message whose accepted digest point has
a non-honest owner, is at most `q / (2^160 - (q + 2^32))`. -/
theorem prEvent_badAt_le (hmode : sk.mode = .regular) {α : Type}
    (oa : OracleComp (gameSpec + signSpec) α) {q : ℕ}
    (hn : IsQueryBoundP oa (isHashQuery · = true) q) (hlt : q + 2 ^ 32 < 2 ^ 160)
    (h : RegInv sk [] s) (hq : otherCount Owner.honest s = 0) (hp : pairs sk (· ∉ []) s = 0) :
    Pr{let z ← advRun sk oa s}[¬ Dirty sk z.2 ∧ ∃ M ∈ z.1.2.map (·.1), BadAt sk z.2 M] ≤
      guessBound q :=
  prEvent_badAt_le_aux hmode oa hn (Nat.sub_ne_zero_of_lt hlt) (Nat.sub_add_cancel hlt.le) h hq hp

end Coverage

end ROM
