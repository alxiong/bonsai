import ROM.CollisionBound
import Surface.Statements
import Roadmap.Attr

/-!
# Direct finish

The assembly of the direct finish (milestone S): the advantage is at most the bound of the
collision classes of F, H and T plus the bounds of the residual events of the extraction theorem.

Plan: `fv/plans/proof-direct.md` (direct finish; organization in Lean); `fv/plans/roadblocks.md`
(mechanism: the pending register).

- `directRun mode A` is the instrumented experiment of the direct finish: the honest structure of
  all positions is computed before the adversary runs, and there is no completion phase.
- `tableOf c` is the table that extends the cache `c` with zero answers. A winning run is read
  under the table of its final cache.
- `ResidualWin kind z`: the adversary wins the run `z`, and its output shows a residual event of
  the given kind (`Bonsai.ResidualEvent`) against the honest structure of the key.
- `collisionWin_or_residualWin`: every winning run shows a collision of F, H or T
  (`ROM.CollisionWin`) or a residual event. It is `Bonsai.extraction_keyGen` on the run.
- `Pending mode b` collects the statements that are not proven: for each kind of residual event
  the bound `b kind q qs` on the probability of `ResidualWin kind`, and for a regular key the
  bound of the collision classes. In custody mode the kind `siblingPreimage` needs no bound.
- `direct_bound`: from `Pending mode b`, `Statements.Bound mode 1 0 η` with
  `η q qs = Σ kind, b kind q qs`. `direct_bound_linear` moves the parts of the pending bounds
  that are multiples of `q / 2^160` into the constant `c`.

`Pending` is a hypothesis, not a theorem: no statement here is assumed. The release theorem exists
once its fields are proven (`fv/plans/roadblocks.md`).
-/

open OracleSpec OracleComp ENNReal

namespace ROM

open Surface Surface.Spec Surface.Oracle Surface.Games Bonsai

/-! ## The run of the direct finish -/

/-- The instrumented experiment of the direct finish, run against the random oracle with owners
from the empty cache: the honest structure of all positions is computed before the adversary
runs. The result is the transcript and the final state (cache and log of owners). -/
def directRun (mode : Mode) (A : Adversary) : ProbComp (Transcript × OwnedCache Owner hashSpec) :=
  (simulateQ (ownedRomImpl Owner hashSpec)
    (instrumented mode A (fun sk => honestStructure sk (OracleComp gameSpec) Hashes.oracle)
      fun _ => pure ())).run OwnedCache.empty

/-- The zero answer at a point. -/
def zeroOut : (point : Point) → point.Out
  | .blake2s _ => Vector.replicate 20 0
  | .blake2b _ => Vector.replicate 64 0
  | .blake2bKey40 _ _ => Vector.replicate 64 0
  | .blake2bKey20 _ _ => Vector.replicate 64 0

/-- The table that answers a cached point with the cached answer and every other point with
zeros. -/
def tableOf (c : hashSpec.QueryCache) : QueryImpl hashSpec Id :=
  ⟨fun point => (c point).getD (zeroOut point)⟩

theorem tableOf_agrees (c : hashSpec.QueryCache) : c.AgreesWithFn (tableOf c) := by
  intro point out h
  simp [tableOf, h]

/-- **The adversary wins by a residual event.** The adversary wins the run `z`, its signature
decodes to `σ`, and under the table of the final cache `σ` shows a residual event of the kind
`kind` against the honest structure of the key, at the position and FORS indices of its
digest. -/
def ResidualWin (kind : ResidualKind) (z : Transcript × OwnedCache Owner hashSpec) : Prop :=
  z.1.wins = true ∧ ∃ σ : Signature, Signature.decode z.1.sig = some σ ∧
    ResidualEvent (Hashes.ofTable (tableOf z.2.cache)) z.1.sk.toSeeds
      (positionJ (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R z.1.sk.publicKey
        z.1.M).run)
      (forsIndices (messageDigest (Hashes.ofTable (tableOf z.2.cache)) σ.R z.1.sk.publicKey
        z.1.M).run) σ kind

section Assembly

variable {mode : Mode} {A : Adversary} {q qs : ℕ}

/-- Under a table that agrees with the final cache, key generation gives the key of the
transcript. -/
theorem keyGen_tableOf {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun mode A)) :
    (keyGen (Hashes.ofTable (tableOf z.2.cache)) z.1.K z.1.S mode).run = z.1.sk :=
  (natural_keyGen _ _ _).ofTable_of_ofCache
    (transcriptWith_reads_cache (mem_support_run_transcriptWith hz)).1 (tableOf_agrees _)

/-- **Extraction on the run.** Every winning run of the direct finish shows a collision of F, H
or T, or a residual event of some kind. -/
theorem collisionWin_or_residualWin {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun mode A)) (hwin : z.1.wins = true) :
    CollisionWin z ∨ ∃ kind, ResidualWin kind z := by
  have hk := keyGen_tableOf hz
  obtain ⟨hver, -⟩ := forgery_of_wins_instrumented hz hwin (tableOf_agrees z.2.cache)
  obtain ⟨pk, σ, hpk, hσ, hvs⟩ := verify_run_true _ _ _ _ hver
  obtain rfl : (keyGen (Hashes.ofTable (tableOf z.2.cache)) z.1.K z.1.S mode).run.publicKey = pk :=
    Option.some.inj ((Bonsai.SpecLemmas.PublicKey.decode_encode _).symm.trans hpk)
  have hev := extraction_keyGen _ _ _ _ _ _ hvs
  rw [hk] at hev hvs
  rcases hev.collision_or_residual (fun t => forsIndices_lt _ t) with hc | ⟨kind, hr⟩
  · exact .inl ⟨_, σ, tableOf_agrees _, hσ, hvs, hc⟩
  · exact .inr ⟨kind, hwin, σ, hσ, hr⟩

/-- **Calls of the honest structure have honest owners.** In a run of the direct finish, with a
table `f` that agrees with the final cache: the point of every call that the honest structure at
a position `J` evaluates under `f` is logged in the final state with an honest owner. With
`Bonsai.path_evaluated` and `Bonsai.digit_evaluated` this covers the honest calls of the
collision events and the accepted honest digit-hash calls. -/
theorem honest_owner_of_evaluated {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun mode A)) {f : QueryImpl hashSpec Id}
    (hf : z.2.cache.AgreesWithFn f) (J : UInt32) {c : Call}
    (hc : Evaluated (trace (structureAt (Hashes.ofTable f).logging z.1.sk.toSeeds J)) c) :
    ∃ o : Owner, o.honest = true ∧ (o, c.point) ∈ z.2.log := by
  obtain ⟨c₀, hle, hgc, hown⟩ := exists_cache_of_natural_pre natural_honestStructure hz
  have htr := ((natural_structureAt _ _).trace_of_ofCache
    (forM_option_mem hgc (mem_allPositions J)) (agreesWithFn_of_le hle hf)).2
  obtain ⟨q, hq, hqp⟩ := hc
  exact hown _ (by rw [← hqp, htr q hq]; rfl)

/-- **Calls of the verification are cached.** In a run of the direct finish, with a table `f`
that agrees with the final cache: if the adversary's signature decodes to `σ`, the point of every
call that `verifySignature` evaluates on it under `f` is in the final cache. With
`Bonsai.forged_evaluated` and `Bonsai.forged_digit_evaluated` this covers the forged calls of the
collision events. -/
theorem cached_of_verify_evaluated {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun mode A)) {f : QueryImpl hashSpec Id}
    (hf : z.2.cache.AgreesWithFn f) {σ : Signature} (hσ : Signature.decode z.1.sig = some σ)
    {c : Call}
    (hc : Evaluated
      (trace (verifySignature (Hashes.ofTable f).logging z.1.sk.publicKey z.1.M σ)) c) :
    (z.2.cache c.point).isSome = true := by
  have htv := (verifyTrace_of_ofCache
    (transcriptWith_reads_cache (mem_support_run_transcriptWith hz)).2.2 hf).2
  obtain ⟨q, hq, hqp⟩ := hc
  rw [← trace_verify (Hashes.ofTable f) z.1.pk z.1.M z.1.sig _ σ
    (Bonsai.SpecLemmas.PublicKey.decode_encode _) hσ] at hq
  rw [← hqp, htv q hq]
  rfl

/-- A custody key shows no preimage of a derived sibling. -/
theorem not_residualWin_siblingPreimage {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun .custody A)) : ¬ ResidualWin .siblingPreimage z := by
  rintro ⟨-, σ, -, h⟩
  refine ResidualEvent.not_siblingPreimage_of_custody ?_ h
  rw [← keyGen_tableOf hz]
  rfl

end Assembly

/-! ## The pending register and the bound -/

/-- **The statements of the direct finish that are not proven**, for a key of mode `mode` and
bounds `b kind q qs`. Each field is a bound on an event of `directRun mode A`, for every adversary
of cost at most `q` with at most `qs` signing queries within the budget of the mode.

The kinds, with the event class of `fv/plans/proof-direct.md` that bounds each:

- `digitCollision`: a second preimage of the accepted honest digit hash (a designated target);
- `searchExhausted`: an exhausted honest counter search on the path of the forgery (PROB2);
- `hiddenChainValue`: a preimage with a hidden honest input, a chain value below the revealed
  digit (R2);
- `secretsHonest`: every FORS secret of the forgery is honest: a hidden FORS secret (R2), or all
  of them revealed by signing answers (FORS coverage, B3);
- `siblingPreimage`: regular keys only, the preimage of a derived sibling (L3P). -/
structure Pending (mode : Mode) (b : ResidualKind → ℕ → ℕ → ℝ≥0∞) : Prop where
  /-- The probability that the adversary wins by a residual event of each kind. In custody mode
  the kind `siblingPreimage` is not needed. -/
  residual : ∀ kind : ResidualKind, (mode = .custody → kind ≠ .siblingPreimage) →
    ∀ (A : Adversary) (q qs : ℕ), SignerHyp mode qs → A.QueryBound q qs →
      Pr{let z ← directRun mode A}[ResidualWin kind z] ≤ b kind q qs
  /-- For a regular key, the collision classes of F, H and T. -/
  regularCollision : mode = .regular → ∀ (A : Adversary) (q qs : ℕ), SignerHyp mode qs →
    A.QueryBound q qs → Pr{let z ← directRun mode A}[CollisionWin z] ≤ q / 2 ^ 160

/-- **The advantage, from the pending bounds.** The advantage is at most the bound `q / 2^160` of
the collision classes of F, H and T plus the bounds of the residual events. -/
theorem advantage_le_of_pending {mode : Mode} {b : ResidualKind → ℕ → ℕ → ℝ≥0∞}
    (hp : Pending mode b) (A : Adversary) (q qs : ℕ) (hs : SignerHyp mode qs)
    (hA : A.QueryBound q qs) :
    advantage mode A ≤ q / 2 ^ 160 + ∑ kind, b kind q qs := by
  rw [advantage_eq_prEvent_instrumented mode A
    (fun sk => honestStructure sk (OracleComp gameSpec) Hashes.oracle) fun _ => pure ()]
  have hcoll : Pr{let z ← directRun mode A}[CollisionWin z] ≤ q / 2 ^ 160 := by
    cases mode with
    | custody => exact prEvent_collisionWin_le hA
    | regular => exact hp.regularCollision rfl A q qs hs hA
  have hres : ∀ kind, Pr{let z ← directRun mode A}[ResidualWin kind z] ≤ b kind q qs := by
    intro kind
    by_cases hk : mode = .custody → kind ≠ .siblingPreimage
    · exact hp.residual kind hk A q qs hs hA
    · simp only [Classical.not_imp, not_not] at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz =>
        not_residualWin_siblingPreimage hz).le.trans zero_le
  calc Pr{let z ← directRun mode A}[z.1.wins = true]
      ≤ Pr{let z ← directRun mode A}[CollisionWin z ∨ ∃ kind, ResidualWin kind z] :=
        prEvent_mono_of_support _ _ _ fun z hz hwin => collisionWin_or_residualWin hz hwin
    _ ≤ Pr{let z ← directRun mode A}[CollisionWin z] +
          Pr{let z ← directRun mode A}[∃ kind, ResidualWin kind z] := prEvent_or_le _ _ _
    _ ≤ q / 2 ^ 160 + ∑ kind, b kind q qs :=
        add_le_add hcoll ((prEvent_exists_le _ _).trans (Finset.sum_le_sum fun kind _ => hres kind))

/-- **The direct bound, from the pending register.** With the residual events bounded by
`b kind q qs`, a key of mode `mode` satisfies the EU-CMA bound with `c = 1`, `c₀ = 0` and
`η q qs = Σ kind, b kind q qs`. -/
@[roadmap "DIRECT"]
theorem direct_bound (mode : Mode) (b : ResidualKind → ℕ → ℕ → ℝ≥0∞) (hp : Pending mode b) :
    Statements.Bound mode 1 0 fun q qs => ∑ kind, b kind q qs := by
  intro A q qs hs hA
  simpa using advantage_le_of_pending hp A q qs hs hA

/-- **The direct bound with per-kind constants.** If the bound of each kind of residual event is
at most `c kind * q / 2^160 + η kind q qs`, then a key of mode `mode` satisfies the EU-CMA bound
with the constant `1 + Σ kind, c kind`, `c₀ = 0` and the lower-order term `Σ kind, η kind q qs`.
The summand 1 is the constant of the collision classes of F, H and T together. -/
theorem direct_bound_linear (mode : Mode) (b : ResidualKind → ℕ → ℕ → ℝ≥0∞)
    (hp : Pending mode b) (c : ResidualKind → ℝ≥0∞) (η : ResidualKind → ℕ → ℕ → ℝ≥0∞)
    (hb : ∀ kind q qs, b kind q qs ≤ c kind * q / 2 ^ 160 + η kind q qs) :
    Statements.Bound mode (1 + ∑ kind, c kind) 0 fun q qs => ∑ kind, η kind q qs := by
  intro A q qs hs hA
  refine (advantage_le_of_pending hp A q qs hs hA).trans
    ((add_le_add le_rfl (Finset.sum_le_sum fun kind _ => hb kind q qs)).trans (le_of_eq ?_))
  simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul, add_zero, add_mul,
    one_mul, add_assoc]

end ROM
