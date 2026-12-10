import Roadmap.L7

/-!
# L6: PRE from SPR and DSPR

SM-PRE of a tweakable hash from SM-DSPR and SM-TCR.

Plan: `fv/plans/proof-compositional.md`.

Lemma L6 of the notes for a tweakable hash: for every SM-PRE adversary `adv`,
`preAdvantage C m adv ≤ dsprAdvantage C m (L7.toDspr m (ofPre adv)) +
3 * tcrAdvantage C m (L7.toTcr m (ofPre adv))` (`preAdvantage_le`).

SM-PRE is T-openPRE without opening queries: `ofPre adv` is the T-openPRE adversary with the
stages of `adv`, T-openPRE of `ofPre adv` is SM-PRE of `adv` (`openPre_ofPre`), and the bound is
L7 (`L7.openPreAdvantage_le`) for `ofPre adv`.
-/

open OracleSpec OracleComp ENNReal

namespace Roadmap.L6

open Surface.Notions

variable {P T Q A X Y : Type}

/-- An SM-PRE adversary as a T-openPRE adversary that opens nothing. -/
def ofPre (adv : PreAdversary P Q A X Y) : OpenPreAdversary P Q A X Y where
  State := adv.State
  choose := adv.choose
  forge targets st p := liftM (adv.forge targets st p)

/-- A computation without opening queries leaves the opened indices unchanged. -/
theorem run_liftM {α : Type} (targets : List (A × X × Y)) (oa : ProbComp α) (s : List ℕ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (List ℕ) ProbComp) +
      openOracle targets) (liftM oa)).run s = (fun x => (x, s)) <$> oa := by
  simp [QueryImpl.simulateQ_add_liftM_left]

/-- T-openPRE of an adversary that opens nothing is SM-PRE. -/
theorem openPre_ofPre [SampleableType P] [SampleableType X] [DecidableEq T] [DecidableEq Y]
    (C : Collection P T Q Y) (m : Member P T A X Y) (adv : PreAdversary P Q A X Y) :
    openPre C m (ofPre adv) = smPre C m adv := by
  simp only [openPre, smPre, ofPre, run_liftM, bind_map_left, List.not_mem_nil,
    not_false_eq_true, true_and]

/-- **L6.** SM-PRE from SM-DSPR and SM-TCR. -/
@[roadmap "L6"]
theorem preAdvantage_le [SampleableType P] [SampleableType X] [DecidableEq T] [DecidableEq X]
    [DecidableEq Y] (C : Collection P T Q Y) (m : Member P T A X Y)
    (adv : PreAdversary P Q A X Y) :
    preAdvantage C m adv ≤ dsprAdvantage C m (L7.toDspr m (ofPre adv)) +
      3 * tcrAdvantage C m (L7.toTcr m (ofPre adv)) := by
  rw [preAdvantage, ← openPre_ofPre]
  exact L7.openPreAdvantage_le C m (ofPre adv)

end Roadmap.L6
