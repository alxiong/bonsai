import ROM.T7B
import Bonsai.T6BMain
import Bonsai.T6BQueries
import Bonsai.T6BQueriesPrf
import Bonsai.T6BCountsWots
import Surface.Statements

/-!
# T6-B as a headline statement

T6-B in the form of `Surface.Statements.StandardModel`.

Plan: `fv/plans/proof-compositional.md`.

`standardModel mode` states T6-B for the experiment of `Surface/Games.lean` with every hash query
answered by a fixed hash family: for every hash family `H` and every adversary `A`,
`Statements.advantageAt H mode A ≤ Bonsai.T6B.bound H mode A`, with `A` read as an adversary of
`Bonsai/T6B.lean` (`ROM.T7B.toStandard`, the same program). The bound and its adversaries are
those of `Bonsai/T6BMain.lean`. The proof is `Bonsai.T6B.advantage_le` and the agreement of the
two experiments (`ROM.T7B.advantage_eq_prEvent_simulateQ`).

`isQueryBoundP_redItsr`: for an adversary with at most `q_s` signing queries
(`Surface.Games.Adversary.QueryBound`), the ITSR adversary of the bound asks at most `q_s` ITSR
queries. `isQueryBoundP_redPrf`: for such an adversary, the PRF adversary for SK.prf asks at most
`q_s` function queries for a custody key and `2^32 q_s` for a regular key outside the inputs of
the derived siblings.

This file is below the ROM line only because `Surface/Statements.lean` imports the oracle
declaration: the theorem uses no random oracle.
-/

open OracleSpec OracleComp ENNReal

namespace ROM.T6B

open Surface Surface.Spec Surface.Games

/-- **T6-B.** For every hash family and every adversary, the EU-CMA advantage against the hash
family is at most the bound of `Bonsai/T6BMain.lean`: the advantages of explicit adversaries
against the notions of `Surface/Notions.lean`, and the exhaustion term. -/
theorem standardModel (mode : Mode) :
    Statements.StandardModel mode fun H A => Bonsai.T6B.bound H mode (T7B.toStandard A) := by
  intro H A
  have h := T7B.advantage_eq_prEvent_simulateQ (T7B.tableOf H) mode A
  rw [T7B.ofTable_query] at h
  show Statements.advantageAt H mode A ≤ Bonsai.T6B.bound H mode (T7B.toStandard A)
  calc Statements.advantageAt H mode A
      = Bonsai.T6B.advantage H mode (T7B.toStandard A) := h.symm
    _ ≤ Bonsai.T6B.bound H mode (T7B.toStandard A) :=
      Bonsai.T6B.advantage_le H mode (T7B.toStandard A)

/-- **The ITSR adversary of T6-B asks at most `q_s` ITSR queries** for an adversary of the
experiment of `Surface/Games.lean` with at most `q_s` signing queries. -/
theorem isQueryBoundP_redItsr {q qs : ℕ} (H : Hashes Id) (mode : Mode) (A : Games.Adversary)
    (hA : A.QueryBound q qs) :
    IsQueryBoundP (Bonsai.T6B.redItsr H mode (T7B.toStandard A)) Bonsai.T6B.IsFun qs :=
  Bonsai.T6B.isQueryBoundP_redItsr H mode _ qs fun pk =>
    IsQueryBoundP.of_imp (fun t ht => by
      rcases t with t | M
      · exact absurd ht id
      · rfl) (hA.sign pk)

/-- **The PRF adversary for SK.prf asks at most `q_s · randomizerQueries mode` function queries
outside the inputs of the derived siblings** for an adversary of the experiment of
`Surface/Games.lean` with at most `q_s` signing queries. -/
theorem isQueryBoundP_redPrf {q qs : ℕ} (H : Hashes Id) (mode : Mode) (A : Games.Adversary)
    (hA : A.QueryBound q qs) :
    IsQueryBoundP (Bonsai.T6B.redPrf H mode (T7B.toStandard A))
      (fun t => ¬ Bonsai.T6B.Queries.AnySibIn mode t)
      (qs * Bonsai.T6B.Queries.randomizerQueries mode) :=
  Bonsai.T6B.Queries.isQueryBoundP_redPrf H mode _ qs fun pk =>
    IsQueryBoundP.of_imp (fun t ht => by
      rcases t with t | M
      · exact absurd ht id
      · rfl) (hA.sign pk)

end ROM.T6B
