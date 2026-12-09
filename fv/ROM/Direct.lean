import ROM.CollisionBound

/-!
# Direct finish

The run of the direct finish (milestone S), and the extraction theorem on it: a winning run shows
a collision of F, H or T or a residual event.

Plan: `fv/plans/proof-direct.md` (direct finish; organization in Lean; the assembly).

- `directRun mode A` is the instrumented experiment of the direct finish: the honest structure of
  all positions is computed before the adversary runs, and there is no completion phase.
- `tableOf c` is the table that extends the cache `c` with zero answers. A winning run is read
  under the table of its final cache.
- `ResidualWin kind z`: the adversary wins the run `z`, and its output shows a residual event of
  the given kind (`Bonsai.ResidualEvent`) against the honest structure of the key.
- `collisionWin_or_residualWin`: every winning run shows a collision of F, H or T
  (`ROM.CollisionWin`) or a residual event. It is `Bonsai.extraction_keyGen` on the run.
- `keyGen_tableOf`: the key of the run is the key that key generation computes under the table
  of the final cache. `honest_owner_of_evaluated` and `cached_of_verify_evaluated`: under a table
  that agrees with the final cache, the calls of the honest structure are logged with an honest
  owner, and the calls of the final verification are cached.
- `not_residualWin_siblingPreimage`: a custody key shows no residual event of the kind
  `siblingPreimage`.

The collision classes are bounded in `ROM/CollisionBound.lean`, and the modules above this one
bound the residual events (`ROM/Digit.lean`, `ROM/Exhaustion.lean`, `ROM/Sibling.lean`,
`ROM/HiddenBound.lean`, `ROM/CoverageBound.lean`, `ROM/CoverageRegularBound.lean`).
`ROM/Assembly.lean` adds the bounds.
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

section Run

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
  exact hown _ (by rw [← hqp, htr q (mem_trace.mp hq)]; rfl)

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

end Run

end ROM
