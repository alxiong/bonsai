import Bonsai.T6BCounts
import Bonsai.T6BFors

/-!
# T6-B: the number of targets of the T-openPRE reduction

The first stage of `redOpen` asks one target at every address of `Bonsai.T6B.Fors.leafAddrs`, the
addresses of the FORS leaves of the positions of the bottom layer. Their number is at most the
count `q8 = 18 · 2^42` of Table 2 at Bonsai's parameters, one per FORS secret
(`length_leafAddrs_le`).

Plan: `fv/plans/review-guide.md` (target counts).

The list `Bonsai.T6B.Fors.leafAddrs` has no repetition and every address of it is in the set
`leafAddrs` of `Bonsai/T6BCounts.lean`, the image of a product of ranges, whose cardinality is at
most `2^32 · (18 · 2^10)`. The bound counts the FORS leaves of every position, so it holds in both
modes.

The statement `length_targets_open_run` is the same bound for the experiment: in every outcome of
the first stage of `redOpen` under the oracles of T-openPRE at the public seed `S`, started from
the empty records, the list of targets has at most that length.
-/

open OracleSpec OracleComp

namespace Bonsai.T6B.Counts

open Surface.Spec Surface.Notions

/-- The count `q8` of Table 2 at Bonsai's parameters. -/
theorem q8_bonsai : Roadmap.Counts.q8 Roadmap.Counts.bonsai = 2 ^ 32 * (18 * 2 ^ 10) :=
  Roadmap.Counts.bonsai_counts.2.2.2.2.2.2.2.trans (by norm_num)

/-- The first stage of `redOpen` asks at most `q8` targets: one for each FORS secret. -/
theorem length_leafAddrs_le :
    Fors.leafAddrs.length ≤ Roadmap.Counts.q8 Roadmap.Counts.bonsai := by
  rw [← List.toFinset_card_of_nodup Fors.leafAddrs_nodup]
  refine (Finset.card_le_card fun A hA => ?_).trans
    (card_leafAddrs.trans (le_of_eq q8_bonsai.symm))
  rw [List.mem_toFinset, Fors.mem_leafAddrs] at hA
  obtain ⟨J, x, hx, rfl⟩ := hA
  exact mem_leafAddrs ⟨J, x, hx, rfl⟩

/-- In every outcome of the first stage of `redOpen`, at most `q8` targets. -/
theorem length_targets_open_run (H : Hashes Id) (mode : Mode) (A : Adversary) (S : Node)
    (o : (Address → Node) × List (Address × Node × Node) × List Tweak)
    (ho : o ∈ support ((simulateQ (stageOracles (preChallenge (memberF H) S) (collection H) S)
      (redOpen H mode A).choose).run ([], []))) :
    o.2.1.length ≤ Roadmap.Counts.q8 Roadmap.Counts.bonsai := by
  have hc : (simulateQ (stageOracles (preChallenge (memberF H) S) (collection H) S)
      (redOpen H mode A).choose).run ([], []) = (do
        let sec ← ($ᵗ (Address → Node) : ProbComp _)
        let xs ← Fors.leafAddrs.mapM fun _ => ($ᵗ Node : ProbComp Node)
        pure (sec, (Fors.trip H S (Fors.leafAddrs.zip xs), []))) := Fors.run_openChoose H S
  rw [hc] at ho
  simp only [MonadAttach.support_bind, support_uniformSample, Set.mem_univ, Set.iUnion_true,
    MonadAttach.support_pure] at ho
  obtain ⟨sec, ho⟩ := Set.mem_iUnion.mp ho
  obtain ⟨xs, ho⟩ := Set.mem_iUnion.mp ho
  obtain ⟨-, ho⟩ := Set.mem_iUnion.mp ho
  obtain rfl := Set.mem_singleton_iff.mp ho
  refine le_trans ?_ length_leafAddrs_le
  show (Fors.trip H S (Fors.leafAddrs.zip xs)).length ≤ Fors.leafAddrs.length
  rw [Fors.trip, List.length_map, List.length_zip]
  exact min_le_left _ _

end Bonsai.T6B.Counts
