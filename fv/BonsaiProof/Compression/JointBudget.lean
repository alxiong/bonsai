import BonsaiProof.Compression.JointTable
import BonsaiProof.Compression.WalkChain
import BonsaiProof.Compression.OpenTwin

/-!
# One query budget for hidden WOTS steps and FORS leaves

The budget counts raw queries at either shape. Uniform samples, private queries and
compressions at other shapes are free. The two logs can grow by at most one charged
entry per query, including when the adversary interleaves the two kinds of search.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Joint

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Compression
  BonsaiProof.ROM

variable {I J Sct α : Type} [DecidableEq I] [DecidableEq J]
  (w : I → ℕ → Vector UInt32 8 → Input UInt32) (n : ℕ)
  (o : J → Sct → Input UInt32) (sec : J → Sct)

theorem open_log_cases (t : (ooSpec J Sct).Domain) (s : OState J)
    {z : (ooSpec J Sct).Range t × OState J} (hz : z ∈ support ((idealO o sec t).run s)) :
    z.2.1.1.log = s.1.1.log ∨
      ∃ tag x, t = .inl (.inr (tag, x)) ∧ z.2.1.1.log = (tag, x) :: s.1.1.log := by
  rcases t with t | i | i
  · rw [idealO_run_inl, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rcases step_cases t s.1.1 hy with h | ⟨tag, x, u, rfl, -, h⟩
    · exact .inl (by simp only [h])
    · exact .inr ⟨tag, x, rfl, by simp only [h]; rfl⟩
  · left
    rw [idealO_run_hid] at hz
    split_ifs at hz
    · rw [support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      rfl
    · rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
  · left
    rw [idealO_run_open] at hz
    split_ifs at hz <;> rw [support_pure, Set.mem_singleton_iff] at hz <;> subst hz
    · unfold openStep
      split <;> rfl
    · rfl
    · rfl

def charged (cw co : Side) : (sharedSpec I J Unit).Domain → Bool
  | .inl (.inr (_, x)) => cw x || co x
  | _ => false

def used (cw co : Side) (s : WState I × OState J) : ℕ :=
  (s.1.1.1.log.countP fun e => cw e.2) + (s.2.1.1.log.countP fun e => co e.2)

variable (side cw co : Side)

noncomputable abbrev routedIdeal :=
  pair (idealW w n) (idealO o sec) ∘ₛ route side

theorem used_step (t : (sharedSpec I J Sct).Domain) (s : WState I × OState J)
    {z : (sharedSpec I J Sct).Range t × WState I × OState J}
    (hz : z ∈ support ((routedIdeal w n o sec side t).run s)) :
    used cw co z.2 ≤ used cw co s + if charged cw co t then 1 else 0 := by
  rcases t with (k | ⟨tag, x⟩) | (i | j)
  · simp only [routedIdeal, QueryImpl.apply_compose, route, simulateQ_spec_query, pair,
      StateT.run_mk, idealW_run_inl, ownedRomImpl_run_inl, support_map] at hz
    obtain ⟨_, ⟨_, ⟨u, -, rfl⟩, rfl⟩, rfl⟩ := hz
    exact Nat.le_add_right _ _
  · cases hx : side x <;>
      simp only [routedIdeal, QueryImpl.apply_compose, route, hx, Bool.false_eq_true, ↓reduceIte,
        simulateQ_spec_query, pair, StateT.run_mk, idealW_run_inl, idealO_run_inl,
        support_map] at hz
    · obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hz
      rcases step_cases _ _ hu with h | ⟨tag', x', v, e, -, h⟩
      · simp [used, h]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj e)
        simp only [used, h, OwnedCache.record, charged, List.countP_cons]
        simp only [Bool.or_eq_true]; split_ifs <;> first | omega | tauto
    · obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hz
      rcases step_cases _ _ hu with h | ⟨tag', x', v, e, -, h⟩
      · simp [used, h]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj e)
        simp only [used, h, OwnedCache.record, charged, List.countP_cons]
        simp only [Bool.or_eq_true]; split_ifs <;> first | omega | tauto
  · simp only [routedIdeal, QueryImpl.apply_compose, route, simulateQ_spec_query, pair,
      StateT.run_mk, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rcases idealW_log_cases _ _ hy with h | ⟨_, _, h, -⟩
    · simp [used, h]
    · cases h
  · simp only [routedIdeal, QueryImpl.apply_compose, route, simulateQ_spec_query, pair,
      StateT.run_mk, support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rcases open_log_cases o sec _ _ hy with h | ⟨_, _, h, -⟩
    · simp [used, h]
    · cases h

theorem used_le (p : OracleComp (sharedSpec I J Sct) α) {q : ℕ}
    (hp : IsQueryBoundP p (charged cw co · = true) q) (s : WState I × OState J)
    {z : α × WState I × OState J}
    (hz : z ∈ support ((simulateQ (routedIdeal w n o sec side) p).run s)) :
    used cw co z.2 ≤ used cw co s + q := by
  induction p using OracleComp.inductionOn generalizing s q with
  | pure x =>
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Nat.le_add_right _ _
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hp
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have h := used_step w n o sec side cw co t s hy
    have h' := ih y.1 (hp.2 y.1) y.2 hz
    cases ht : charged cw co t <;> simp [ht] at h h' hp <;> omega

/-! ## The Bonsai partition -/

open BonsaiSpec.Concrete.Blake2 BonsaiProof.Scheme BonsaiProof.StandardModel

abbrev Program := sharedSpec Chain LIdx Node

noncomputable def walkSide : Side := fun x => !fShape x

theorem sideW (cv : Vector UInt32 8) (i : Chain) (k : ℕ) (u : Vector UInt32 8) :
    walkSide (.blake2s (wkPt cv i k u)) = true := by
  unfold walkSide
  suffices fShape (.blake2s (wkPt cv i k u)) = false by simp [this]
  apply fShape_of_block
  intro A X hA e
  have eq : i.1.chainStep i.2 k = A := (fBlock_inj e).1
  rw [← eq] at hA
  cases hA

theorem sideO (cv : Vector UInt32 8) (i : LIdx) (x : Node) :
    walkSide (.blake2s (ptO cv i x)) = false := by
  simp [walkSide, fShape_ptO]

noncomputable abbrev idealB (cv : Vector UInt32 8) (secrets : LIdx → Node)
    (p : OracleComp Program α) (s : OCache) :=
  idealRun (wkPt cv) chainSteps (ptO cv) secrets (simulateQ (route walkSide) p) s s

noncomputable abbrev realB (cv : Vector UInt32 8) (secrets : LIdx → Node)
    (p : OracleComp Program α) (s : OCache) :=
  (simulateQ (shared (wkPt cv) chainSteps (ptO cv) secrets) p).run
    (initW ⟨s.cache, []⟩, fun _ => none)

/-- A joint bound on any event certified by a bad point in the joint ideal run. The initial
cache can contain the result of the seed probe, provided it is covered and outside both
charged classes. The budget includes raw queries of either owner. -/
theorem bonsai_le (cv : Vector UInt32 8) (p : OracleComp Program α) {q : ℕ}
    (hp : IsQueryBoundP p (charged (udShape chainK) fShape · = true) q)
    (s : OCache) (hs : s.Covered)
    (hw0 : (s.log.countP fun e => udShape chainK e.2) = 0)
    (ho0 : (s.log.countP fun e => fShape e.2) = 0)
    (P : (LIdx → Node) → α → (cellSpec Chain).QueryCache → OMarks LIdx → Prop)
    (hP : ∀ secrets, ∀ z ∈ support (idealB cv secrets p s),
      P secrets z.1 z.2.1.1.2 z.2.2.2.1 →
        BadW (wkPt cv) chainSteps z.2.1 ∨ BadO (ptO cv) secrets z.2.2) :
    Pr{let secrets ← ($ᵗ (LIdx → Node) : ProbComp _); let z ← realB cv secrets p s}[
      P secrets z.1 z.2.1.1.2 z.2.2] ≤ 1 / 2 ^ 160 * q := by
  refine le_trans ?_ (real_le_budget (simulateQ (route walkSide) p) s s
    (ptInj_wkPt cv) (o := ptO cv) (fun _ _ _ _ he => (ptO_inj he).1)
    (prEvent_wkPt_le cv) (prEvent_ptO_le cv) (udShape chainK) fShape
    (udShape_wkPt cv) (fShape_ptO cv) hs hs
    (fun secrets z => P secrets z.1 z.2.1.1.2 z.2.2.2) hP (q := q) ?_)
  · refine prEvent_bind_mono_of_support _ _ _ fun secrets _ => ?_
    unfold realB
    rw [← run_shared (wkPt cv) chainSteps (ptO cv) secrets walkSide (sideW cv) (sideO cv) p s,
      prEvent_map]
    exact le_rfl
  · intro secrets z hz
    unfold idealRun at hz
    rw [← QueryImpl.simulateQ_compose] at hz
    have hh := used_le (wkPt cv) chainSteps (ptO cv) secrets walkSide
      (udShape chainK) fShape p hp _ hz
    simp only [used, hw0, ho0, zero_add] at hh
    unfold count
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr hh

end BonsaiProof.Compression.Joint
