import ROM.Target
import ROM.Exhaustion
import Bonsai.DigitCalls

/-!
# The digit-hash target (event 5a)

The class "a digit-hash match" of hop G3.4 → G4, bounded in the random-oracle model: a second
preimage of the accepted honest digit hash.

Plan: `fv/plans/proof-direct.md` (the game sequence; direct finish; organization in Lean: the
designated-target lemma); `fv/plans/lemmas.md` (ENC2, OTS1, OTS2, R5).

The declarations of this file other than the headline are in the namespace `ROM.Digit`.

**Headline** (`prEvent_residualWin_digitCollision_le`). For an adversary of cost at most `q`, in
the run of the direct finish (`ROM.directRun`), the probability that the adversary wins by the
residual event `Bonsai.ResidualKind.digitCollision` is at most `q / 2^160`. It holds in both key
modes and has no further hypothesis.

The honest signer evaluates many counters under one digit-hash address, so the honest points are
not unique per address and the collision lemma `ROM.prEvent_honestCollision_le` does not apply.
The proof uses the designated-target lemma of `ROM/Target.lean` instead.

1. **Split.** The run is the experiment up to the end of the phase before the adversary
   (`instrumentedPrefix`), followed by the rest (`instrumentedSuffix`). The phase evaluates the
   honest structure of every position, so the cache at its end settles the counter search of
   every one-time key (`directPrefix_facts`, `searchSettled_of_structureAt`).
2. **Targets.** `digitTweak` is the tweak of a digit-hash point: its public seed and address.
   `digitTarget` designates, from the cache at the end of the phase, at most one target per
   tweak: the digit hash of the accepted counter of the one-time key with that digit-hash address
   (`digitHash_injective`). Rejected counters are not targets.
3. **The forged call is a fresh non-honest sample** (`targetHit_of_residualWin`). The forged
   digit-hash call of a winning run is cached, because verification evaluates it
   (`Bonsai.forged_digit_evaluated`, `ROM.cached_of_verify_evaluated`), and it has the answer of
   the accepted call. It was not sampled by an honest owner: every honestly sampled point is an
   evaluation of key generation, of the honest structure or of `sign`
   (`ROM.honest_point_mem_trace`), and every digit-hash evaluation of these is an evaluation of
   an honest counter search (`DigitOk`); among those of one address only the accepted counter
   qualifies, and the forged call differs from it. So it was sampled after the phase by the
   adversary or the final verification.
4. **Bound.** `ROM.prEvent_bind_targetHit_le` with the 20-byte answers of BLAKE2s points,
   `ε = 2^-160`.

**The digit-hash evaluations of the honest computations** (`Bonsai.Digit.digitOk_structureOn`,
`digitOk_sign`, `not_digit_keyGen`) are in `Bonsai/DigitCalls.lean`, for an arbitrary hash family.
This file uses them under the table of the final cache.

A forged call equal to an honest rejected call is no collision with the accepted call: its answer
does not qualify. This is the case `o.honest = true` of step 3.
-/

open OracleSpec OracleComp ENNReal

namespace ROM

open Surface Surface.Spec Surface.Oracle Surface.Games Bonsai Bonsai.Digit

namespace Digit

/-! ## Targets and the forged call -/

section Target

/-- The tweak of a digit-hash point: the public seed and the address of the call. Other points
have no tweak. -/
def digitTweak (point : Point) : Option (Node × Address) :=
  match Enc.decode Enc.zeroNode point with
  | some (.G S A _ _) => some (S, A)
  | _ => none

/-- The tweak of a digit-hash call is its public seed and its address. -/
theorem digitTweak_point (S : Node) (A : Address) (V : Node) (c : UInt32) :
    digitTweak (Call.G S A V c).point = some (S, A) := by
  rw [digitTweak, Enc.decode_G]

/-- The digit-hash address determines the position of the one-time key (ENC1). -/
theorem digitHash_injective {p p' : Position} (h : p.digitHash = p'.digitHash) : p = p' := by
  obtain ⟨hl, ht, -, ha, -, -⟩ := Classify.address_eq h
  exact Classify.position_eq hl ht ha

open Classical in
/-- **The designated target of a digit-hash address**, under the hash family `H` for the seeds
`k`: the digit hash of the accepted counter of the one-time key whose digit-hash address it is.
There is no target under another public seed, at an address that is not a digit-hash address, or
when the honest search is exhausted. -/
noncomputable def digitTarget (H : Hashes Id) (k : Seeds) (w : Node × Address) : Option Node :=
  if h : w.1 = k.S ∧ ∃ p : Position, p.digitHash = w.2 then
    (Honest.counter H k h.2.choose).map fun r =>
      (digitHash H k.S h.2.choose (Honest.signedNode H k h.2.choose) r.1).run
  else none

/-- The target at the digit-hash address of the one-time key at `p`: the digit hash of the counter
that the honest search at `p` returns. -/
theorem digitTarget_apply (H : Hashes Id) (k : Seeds) (p : Position) :
    digitTarget H k (k.S, p.digitHash) = (Honest.counter H k p).map fun r =>
      (digitHash H k.S p (Honest.signedNode H k p) r.1).run := by
  have h : (k.S, p.digitHash).1 = k.S ∧ ∃ p' : Position, p'.digitHash = (k.S, p.digitHash).2 :=
    ⟨rfl, p, rfl⟩
  rw [digitTarget, dite_eq_left_of_eq_true (eq_true h), digitHash_injective h.2.choose_spec]

variable {mode : Mode} {A : Adversary} {q qs : ℕ}

/-- The phase before the adversary of the direct finish. -/
abbrev directPre (sk : SecretKey) : OracleComp gameSpec Unit :=
  honestStructure sk (OracleComp gameSpec) Hashes.oracle

/-- At the end of the phase before the adversary of the direct finish: every logged point is
cached and has an honest owner, every cached point is logged, and the cache settles the honest
structure of the key. -/
theorem directPrefix_facts {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}
    (hy : y ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (instrumentedPrefix mode directPre)).run OwnedCache.empty)) :
    y.2.Logged ∧ y.2.Covered ∧ (∀ e ∈ y.2.log, e.1.honest = true) ∧
      honestStructure y.1.2.2 Option (Hashes.ofCache y.2.cache) = some () := by
  refine ⟨logged_of_mem_support_run _ logged_empty hy,
    covered_of_mem_support_run _ covered_empty hy,
    honest_of_otherCount_eq_zero Owner.honest (Nat.le_zero.mp
      (otherCount_le_of_mem_support_run Owner.honest
        (isQueryBoundP_instrumentedPrefix mode directPre) OwnedCache.empty hy)), ?_⟩
  unfold instrumentedPrefix at hy
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff, ownedRomImpl_run_liftM, support_map,
    Set.mem_image] at hy
  obtain ⟨_, ⟨K, -, rfl⟩, _, ⟨S, -, rfl⟩, ⟨sk, s₁⟩, -, ⟨_, s₁'⟩, hp, rfl⟩ := hy
  exact (natural_honestStructure sk).ofCache_of_mem_support_run (tagged_run _ _ hp).1

/-- From the adversary on, the instrumented experiment makes at most `q` hash queries with
non-honest owners. -/
theorem isQueryBoundP_instrumentedSuffix (hA : A.QueryBound q qs)
    (post : Transcript → OracleComp gameSpec Unit) (x : Vector UInt8 40 × Node × SecretKey) :
    IsQueryBoundP (instrumentedSuffix A post x) (IsOtherQuery Owner.honest) q := by
  unfold instrumentedSuffix
  exact isQueryBoundP_adversary_verify (hA.hash _) x.2.2 _ fun z valid =>
    isQueryBoundP_zero_bind (isQueryBoundP_tagged_of_honest _ rfl _) fun _ =>
      isQueryBoundP_pure _ _ _

/-- The content of a collision of two digit-hash calls. -/
theorem collision_digit {H : Hashes Id} {c₁ c₂ : Call} (h : Collision H c₁ c₂) {S S' : Node}
    {A A' : Address} {V V' : Node} {c c' : UInt32} (h₁ : c₁ = .G S A V c)
    (h₂ : c₂ = .G S' A' V' c') : (V', c') ≠ (V, c) ∧ H.G S A V' c' = H.G S A V c := by
  cases h with
  | G S₀ A₀ V₀ c₀ V₀' c₀' ne eq =>
    injection h₁ with h1 h2 h3 h4
    injection h₂ with h5 h6 h7 h8
    subst h1 h2 h3 h4 h7 h8
    exact ⟨ne, eq⟩
  | F => cases h₁
  | H => cases h₁
  | T => cases h₁

/-- **The digit-hash collision of the extraction theorem is a hit of the designated target.**
Take a run of the direct finish, split at the end of the phase before the adversary into the
state `y.2` and the rest. If the adversary wins by a digit-hash collision, then a point sampled
after `y.2` by a query with a non-honest owner has, as its answer, the target of its tweak that
the cache of `y.2` designates. -/
theorem targetHit_of_residualWin
    {y : (Vector UInt8 40 × Node × SecretKey) × OwnedCache Owner hashSpec}
    (hy : y ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (instrumentedPrefix mode directPre)).run OwnedCache.empty))
    {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support ((simulateQ (ownedRomImpl Owner hashSpec)
      (instrumentedSuffix A (fun _ => pure ()) y.1)).run y.2))
    (hres : ResidualWin .digitCollision z) :
    TargetHit Owner.honest digitTweak nodeTag
      (digitTarget (Hashes.ofTable (tableOf y.2.cache)) y.1.2.2.toSeeds) y.2 z.2 := by
  have hzd : z ∈ support (directRun mode A) := by
    unfold directRun
    rw [instrumented_eq_prefix_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
    exact ⟨y, hy, hz⟩
  obtain ⟨-, hcov, hhon, hstruct⟩ := directPrefix_facts hy
  have hsk : z.1.sk = y.1.2.2 := by
    have h := mem_support_of_mem_support_simulateQ_run _ _ _ hz
    simp only [instrumentedSuffix, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at h
    obtain ⟨_, -, _, -, _, -, h⟩ := h
    rw [h]
  rw [← hsk] at hstruct ⊢
  have hle : y.2.cache ≤ z.2.cache := (le_of_mem_support_run _ hz).2
  have hf := tableOf_agrees z.2.cache
  have hf₁ := tableOf_agrees y.2.cache
  have hf' : y.2.cache.AgreesWithFn (tableOf z.2.cache) := agreesWithFn_of_le hle hf
  obtain ⟨hwin, σ, hσ, hev⟩ := hres
  -- the verification of the forgery under the table of the final cache
  have hver : (verifySignature (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.publicKey z.1.M
      σ).run = true := by
    have hk := keyGen_tableOf hzd
    obtain ⟨hver, -⟩ := forgery_of_wins_instrumented hzd hwin hf
    obtain ⟨pk, σ', hpk, hσ', hvs⟩ := verify_run_true _ _ _ _ hver
    obtain rfl : (keyGen (Hashes.ofTable (tableOf z.2.cache)) z.1.K z.1.S mode).run.publicKey =
        pk := Option.some.inj ((Bonsai.SpecLemmas.PublicKey.decode_encode _).symm.trans hpk)
    obtain rfl : σ = σ' := Option.some.inj (hσ.symm.trans hσ')
    rw [hk] at hvs
    exact hvs
  -- the forged digit-hash calls are cached
  have hforged : ∀ ℓ : Fin 3, (z.2.cache (Call.G z.1.sk.S
      (pathPos (positionJ (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R
        z.1.sk.publicKey z.1.M).run) ℓ).digitHash
      (Forged.signed (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.S
        (positionJ (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R z.1.sk.publicKey
          z.1.M).run)
        (forsIndices (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R z.1.sk.publicKey
          z.1.M).run) σ ℓ) (sigLayer σ ℓ).counter).point).isSome = true := fun ℓ =>
    cached_of_verify_evaluated hzd hf hσ
      (forged_digit_evaluated (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.publicKey z.1.M σ
        hver ℓ)
  generalize positionJ (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R z.1.sk.publicKey
    z.1.M).run = J at hev hforged
  generalize forsIndices (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R
    z.1.sk.publicKey z.1.M).run = indices at hev hforged
  generalize hH : Hashes.ofTable (tableOf z.2.cache) = H at hev hforged
  cases hev with
  | digitCollision ℓ live c d counter collision =>
    subst hH
    -- the phase before the adversary settles the search at the position of the event
    obtain ⟨V, r, hV, hr⟩ :=
      searchSettled_of_structureAt (forM_option_mem hstruct (mem_allPositions J)) ℓ
    have hVf : Honest.signedNode (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.toSeeds
        (pathPos J ℓ) = V :=
      (natural_signedNode _ _).ofTable_of_ofCache hV hf'
    have hVf₁ : Honest.signedNode (Hashes.ofTable (tableOf y.2.cache)) z.1.sk.toSeeds
        (pathPos J ℓ) = V := (natural_signedNode _ _).ofTable_of_ofCache hV hf₁
    have hrf : Honest.counter (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.toSeeds
        (pathPos J ℓ) = r := by
      rw [Honest.counter, hVf]
      exact (natural_otsCounter _ _ _).ofTable_of_ofCache hr hf'
    have hrf₁ : Honest.counter (Hashes.ofTable (tableOf y.2.cache)) z.1.sk.toSeeds
        (pathPos J ℓ) = r := by
      rw [Honest.counter, hVf₁]
      exact (natural_otsCounter _ _ _).ofTable_of_ofCache hr hf₁
    obtain rfl : r = some (c, d) := hrf.symm.trans counter
    -- the accepted digit hash is cached at the end of the phase
    have hatt : otsAttempt (Hashes.ofCache y.2.cache) z.1.sk.S (pathPos J ℓ) V c =
        some (some d) := searchFrom_option_eq_some_some _ _ _ _ hr
    obtain ⟨g, hg⟩ : ∃ g,
        y.2.cache (Call.G z.1.sk.S (pathPos J ℓ).digitHash V c).point = some g := by
      unfold otsAttempt at hatt
      obtain ⟨g, hg, -⟩ := Option.bind_eq_some_iff.mp hatt
      exact ⟨g, hg⟩
    have hga : tableOf z.2.cache (Call.G z.1.sk.S (pathPos J ℓ).digitHash V c).point = g :=
      hf' hg
    have hga₁ : tableOf y.2.cache (Call.G z.1.sk.S (pathPos J ℓ).digitHash V c).point = g :=
      hf₁ hg
    have htgt : digitTarget (Hashes.ofTable (tableOf y.2.cache)) z.1.sk.toSeeds
        (z.1.sk.S, (pathPos J ℓ).digitHash) = some g := by
      rw [digitTarget_apply, hrf₁, Option.map_some, hVf₁]
      exact congrArg some hga₁
    have hga' : tableOf z.2.cache (Call.G z.1.sk.S (pathPos J ℓ).digitHash
        (Honest.signedNode (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.toSeeds (pathPos J ℓ))
        c).point = g := hVf.symm ▸ hga
    have hqual : qualifies g = true :=
      hga' ▸ ((Bonsai.Ots.otsCounter_eq_some _ _ _ _ _ _).mp counter).1
    obtain ⟨ne, eq⟩ := collision_digit collision rfl rfl
    · -- the forged digit hash is cached, with the accepted answer
      have hcached := hforged ℓ
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hcached
      have heq : tableOf z.2.cache (Call.G z.1.sk.S (pathPos J ℓ).digitHash
          (Forged.signed (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.S J indices σ ℓ)
          (sigLayer σ ℓ).counter).point = g := Eq.trans eq hga'
      obtain rfl : u = g := (hf hu).symm.trans heq
      obtain ⟨o, ho⟩ := covered_of_mem_support_run _ hcov hz _ hcached
      cases hoh : o.honest with
      | false =>
        refine ⟨(o, _), ho, hoh, ?_, u, hu, (z.1.sk.S, (pathPos J ℓ).digitHash),
          digitTweak_point _ _ _ _, htgt⟩
        exact (mem_log_of_mem_support_run _ hz _ ho).resolve_left fun hmem => by
          have := hhon _ hmem
          rw [hoh] at this
          cases this
      | true =>
        exfalso
        -- an honestly sampled digit-hash point is a search evaluation
        have hfin : ∀ q : Query,
            DigitOk (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.toSeeds q →
            q.point = (Call.G z.1.sk.S (pathPos J ℓ).digitHash
              (Forged.signed (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.S J indices σ ℓ)
              (sigLayer σ ℓ).counter).point → False := by
          intro q hok hp
          obtain ⟨p', cnt, hpt, hq'⟩ := hok (by rw [hp]; exact isDigitPoint_G _ _ _ _)
          rw [hp] at hpt
          have hcall : Call.G z.1.sk.S (pathPos J ℓ).digitHash
              (Forged.signed (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.S J indices σ ℓ)
              (sigLayer σ ℓ).counter =
              Call.G z.1.sk.S p'.digitHash
                (Honest.signedNode (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.toSeeds p') cnt :=
            Enc.point_injOn_ofSeed z.1.sk.S rfl rfl hpt
          injection hcall with _ hA hV' hc'
          obtain rfl : pathPos J ℓ = p' := digitHash_injective hA
          obtain ⟨d', hd'⟩ := hq' (by
            rw [← hV', ← hc']
            exact (congrArg qualifies heq).trans hqual)
          rw [counter] at hd'
          have hc : c = cnt := (Prod.mk.inj (Option.some.inj hd')).1
          exact ne (by rw [hV', hc', hc])
        rcases honest_point_mem_trace natural_honestStructure hzd hf ho hoh with
          ⟨q, hq, hp⟩ | ⟨q, hq, hp⟩ | ⟨M, q, hq, hp⟩
        · have := not_digit_keyGen _ _ _ _ q hq
          rw [hp, isDigitPoint_G] at this
          cases this
        · exact hfin q (digitOk_structureOn _ _ _ q hq) hp
        · exact hfin q (digitOk_sign _ _ _ q hq) hp

end Target

end Digit

/-! ## The bound -/

/-- **The digit-hash target bound (event 5a; hop G3.4 → G4).** For an adversary of cost at most
`q`, in the run of the direct finish, the probability that the adversary wins by a digit-hash
collision with the accepted honest digit-hash call is at most `q / 2^160`. It holds in both key
modes, and the constant of this class is 1. -/
theorem prEvent_residualWin_digitCollision_le {mode : Mode} {A : Adversary} {q qs : ℕ}
    (hA : A.QueryBound q qs) :
    Pr{let z ← directRun mode A}[ResidualWin .digitCollision z] ≤ q / 2 ^ 160 := by
  unfold directRun
  rw [instrumented_eq_prefix_bind]
  have h := prEvent_bind_targetHit_le (honest := Owner.honest) (tw := Digit.digitTweak)
    (tag := nodeTag) (ε := 1 / 2 ^ 160) (fun point _ v => prEvent_nodeTag_le point v)
    (instrumentedPrefix mode Digit.directPre) (instrumentedSuffix A fun _ => pure ()) (q := q)
    (Digit.isQueryBoundP_instrumentedSuffix hA _) logged_empty
    (fun x s₁ => Digit.digitTarget (Hashes.ofTable (tableOf s₁.cache)) x.2.2.toSeeds)
    (fun z => ResidualWin .digitCollision z)
    (fun y hy z hz hres => Digit.targetHit_of_residualWin hy hz hres)
  rwa [mul_one_div] at h

end ROM
