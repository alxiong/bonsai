import ROM.CollisionBound

/-!
# Direct finish: the extraction theorem on the run

A winning run of the direct finish (`ROM.directRun`, `ROM/DirectRun.lean`) shows a collision of F,
H or T or a residual event.

Plan: `fv/plans/proof-direct.md` (direct finish; organization in Lean; the assembly).

- `ResidualWin kind z`: the adversary wins the run `z`, and its output shows a residual event of
  the given kind (`Bonsai.ResidualEvent`) against the honest structure of the key, under the
  table of the final cache (`ROM.tableOf`).
- `collisionWin_or_residualWin`: every winning run shows a collision of F, H or T
  (`ROM.CollisionWin`) or a residual event. It is `Bonsai.extraction_keyGen` on the run.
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

/-! ## Residual events on the run -/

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

/-- **Extraction on the run.** Every winning run of the direct finish shows a collision of F, H
or T, or a residual event of some kind. -/
theorem collisionWin_or_residualWin {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun mode A)) (hwin : z.1.wins = true) :
    CollisionWin z ∨ ∃ kind, ResidualWin kind z := by
  have hk := keyGen_tableOf hz
  obtain ⟨hver, -⟩ := forgery_of_wins_instrumented hz hwin (tableOf_agrees z.2.cache)
  obtain ⟨pk, σ, hpk, hσ, hvs⟩ := verify_run_true _ _ _ _ hver
  obtain rfl :
      (keyGen (Hashes.ofTable (tableOf z.2.cache)) ⟨z.1.K⟩ z.1.S mode).run.publicKey = pk :=
    Option.some.inj ((Bonsai.SpecLemmas.PublicKey.decode_encode _).symm.trans hpk)
  have hev := extraction_keyGen _ _ _ _ _ _ hvs
  rw [hk] at hev hvs
  rcases hev.collision_or_residual (fun t => forsIndices_lt _ t) with hc | ⟨kind, hr⟩
  · exact .inl ⟨_, σ, tableOf_agrees _, hσ, hvs, hc⟩
  · exact .inr ⟨kind, hwin, σ, hσ, hr⟩

/-- A custody key shows no preimage of a derived sibling. -/
theorem not_residualWin_siblingPreimage {z : Transcript × OwnedCache Owner hashSpec}
    (hz : z ∈ support (directRun .custody A)) : ¬ ResidualWin .siblingPreimage z := by
  rintro ⟨-, σ, -, h⟩
  refine ResidualEvent.not_siblingPreimage_of_custody ?_ h
  rw [← keyGen_tableOf hz]
  rfl

end Run

end ROM
