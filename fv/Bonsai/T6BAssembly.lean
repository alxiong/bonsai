import Bonsai.T6BItsr
import Bonsai.T6BColl
import Bonsai.T6BSib
import Bonsai.T6BExhaust

/-!
# T6-B: the assembly of the event bounds

The bound of the advantage by the three PRF advantages, the bounds of the six events of `game3`
that need no hidden value, bounds `w` and `u` on the forgery against a one-time key and on the
unrevealed FORS secret, and the exhaustion term. Compositional finish.

Plan: `fv/plans/proof-compositional.md` (the split).

`advantage_le_of` takes the two remaining bounds as hypotheses, on the keys without an exhausted
counter search. `Bonsai/T6BMain.lean` supplies them.
-/

open OracleSpec OracleComp ENNReal

namespace Bonsai.T6B

open Surface Surface.Spec Surface.Notions

/-- **The assembly.** With a bound `u` on the unrevealed FORS secret and a bound `w` on the
forgery against a one-time key, both on the keys without an exhausted counter search, the
advantage is at most the three PRF advantages, the ITSR advantage, `u`, the SM-TCR advantage of
H, the advantage of SM-PRE with uniform targets of H, the SM-TCR advantages of T over 18 and over
53 nodes and of F, `w`, and the exhaustion term. -/
theorem advantage_le_of (H : Hashes Id) (mode : Mode) (A : Adversary) {u w : ℝ≥0∞}
    (hu : Pr{let o ← game3 H mode A}[UnrevealedEv H mode o ∧ ¬ AnyExhaustedEv H mode o] ≤ u)
    (hw : Pr{let o ← game3 H mode A}[WotsForgeEv H mode o ∧ ¬ AnyExhaustedEv H mode o] ≤ w) :
    advantage H mode A ≤ (prfK H).prfAdvantage (redK H mode A) +
      (prfSeed H).prfAdvantage (redSeed H mode A) + (prfPrf H).prfAdvantage (redPrf H mode A) +
      (itsrAdvantage H mode (redItsr H mode A) + u +
        tcrAdvantage (collection H) (memberH H) (redTreeColl H mode A) +
        preUAdvantage (collection H) (memberH H) (redSibling H mode A) +
        tcrAdvantage (collection H) (memberT H 18) (redRootsColl H mode A) +
        tcrAdvantage (collection H) (memberT H 53) (redOtsKeyColl H mode A) +
        tcrAdvantage (collection H) (memberF H) (redLeafColl H mode A) + w +
        exhaustion H mode) := by
  refine (advantage_le_game2 H mode A).trans (add_le_add le_rfl ?_)
  rw [prEvent_game2_eq_game3]
  refine (prEvent_game3_le_exhausted H mode A).trans ?_
  rw [prEvent_anyExhausted]
  gcongr
  · exact prEvent_covered_le H mode A
  · exact prEvent_treeColl_le H mode A
  · exact prEvent_sibling_le H mode A
  · exact prEvent_rootsColl_le H mode A
  · exact prEvent_otsKeyColl_le H mode A
  · exact prEvent_leafColl_le H mode A

end Bonsai.T6B
