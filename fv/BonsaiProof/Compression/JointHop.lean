import BonsaiProof.Compression.JointCost

/-! # A single hidden-input bound for Bonsai -/
open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Joint

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots BonsaiProof.ROM
  BonsaiProof.StandardModel.Fors BonsaiSpec.Security.Compression

open BonsaiSpec.Concrete.Blake2

abbrev Prepared := List Node × Data × Node

variable (mode : Mode) (A : Security.Compression.Adversary) (S : Node) {q qs : ℕ}

noncomputable def start : OracleComp Program Prepared := do
  let ys ← O chals
  let w ← W (setup mode S ys)
  let r ← ordinary (rootX mode S (fun _ => zeroNode,w))
  pure (ys,w,r)

def lower := (simulateQ' embO).comp (simulateQ' wrapO)

noncomputable def sign : Signer Prepared := fun a M =>
  StateT.mapHom lower (signer mode S a.2.1.1 a.2.1.2 (leafOfYs a.1) a.2.2 M)

theorem bw_zero {α : Type} (x : OracleComp xwSpec α) :
    bw.B 0 x → budget.B 0 (W x) := fun h => h

attribute [local irreducible] setup chals rootX

theorem start_free : budget.B 0 (start mode S) := by
  unfold start
  have hy : budget.B 0 (O chals) := freeChals
  have hw : ∀ ys, budget.B 0 (W (setup mode S ys)) := fun ys => bw_zero (setup mode S ys) (freeSetup mode S ys)
  have hr : ∀ w : Data, budget.B 0 (ordinary (rootX mode S (fun _ => zeroNode,w))) :=
    fun w => freeRoot mode S w.1 w.2
  exact budget.zero_bind hy fun ys => budget.zero_bind (hw ys) fun w =>
    budget.zero_bind (hr w) fun _ => budget.pure' _

theorem sign_free (a : Prepared) (M : Bytes) (c : prfSpec.QueryCache) :
    budget.B 0 ((sign mode S a M).run c) := by
  rw [sign, StateT.run_mapHom]
  exact freeSign mode S a.2.1.1 a.2.1.2 (leafOfYs a.1) a.2.2 M c

theorem lower_lift {α : Type} (x : OracleComp xSpec α) :
    lower (liftO x) = ordinary x := O_lift x

theorem lower_bind {α β : Type} (x : OracleComp xoSpec α) (k : α → OracleComp xoSpec β) :
    O (x >>= k) = (O x >>= fun a => O (k a)) := MonadHom.mmap_bind lower x k

theorem as_experiment :
    program mode A S =
      (fun z => (z.1.1.2.2,z.1.2,z.2)) <$>
        experiment S (start mode S) (fun a => a.2.2) (sign mode S) A := by
  unfold program phases experiment finish attack start
  simp only [bind_assoc, pure_bind, map_bind, map_pure]
  refine bind_congr fun ys => bind_congr fun w => ?_
  unfold stage stage2O
  rw [lower_bind, O_lift]
  refine bind_congr fun r => ?_
  rw [lower_bind]
  have h (M : Bytes) :
      StateT.mapHom lower (signer mode S w.1 w.2 (leafOfYs ys) r M) =
        sign mode S (ys,w,r) M := rfl
  change (lower _ >>= _) = _
  rw [← StateT.run_mapHom, map_forgeRunC]
  simp only [mapHom_liftM, lower_lift, h]
  refine bind_congr fun z => ?_
  rw [lower_bind, O_lift]
  refine bind_congr fun v => ?_
  simp only [O, simulateQ_pure]

theorem zero_probe {z : Node × OCache} (hz : z ∈ support (runO (probe S) OwnedCache.empty))
    {cls : Security.Compression.Query → Bool} (ho : LogOutside cls z.2) :
    (z.2.log.countP fun e => cls e.2) = 0 := by
  have h := freshOtherCount_le_of_mem_support_runO (oa := probe S) (q := 0)
    (direct_hashesX (Call.H S probeAddr zeroNode zeroNode).point) hz
  apply Nat.eq_zero_of_le_zero
  refine le_trans ?_ h
  exact List.countP_mono_left fun e he hc => by rw [ho e he hc]; rfl

theorem inner (hA : A.QueryBound q qs) {z : Node × OCache}
    (hz : z ∈ support (runO (probe S) OwnedCache.empty)) :
    Pr{let sec ← ($ᵗ (LIdx → Node) : ProbComp _); let u ← runO (runX mode A S sec) z.2}[
      Success S sec u.1] ≤ 1 / 2 ^ 160 * q := by
  obtain ⟨⟨cv,hcv⟩,hc⟩ := probe_spec S hz
  refine le_trans ?_ (experiment_le cv S (start mode S) (fun a => a.2.2) (sign mode S) A
    (start_free mode S) (sign_free mode S) hA z.2 hc hcv
    (zero_probe S hz (probe_logOutside chainK S hz)) (zero_probe S hz (logOutside_probe_F S hz)))
  refine prEvent_bind_mono_of_support _ _ _ fun sec _ => ?_
  have h : out <$> realB cv sec (program mode A S) z.2 =ᵈ
      Prod.fst <$> runO (runX mode A S sec) z.2 :=
    phases_eq cv sec S chals (setup mode S) (stage mode A S) z.2 hcv
  rw [as_experiment] at h
  have he := h.prEvent_eq (Success S sec)
  simp only [realB, simulateQ_map, StateT.run_map, prEvent_map] at he
  exact he.symm.le

/-- Both guesses together cost at most one unit per adversary compression,
including the verification trace. No comparison of counts between games. -/
theorem avg_hidden_le (hA : A.QueryBound q qs) :
    avgEv mode A HiddenEv ≤ 1 / 2 ^ 160 * q := by
  refine (avg_mono fun g => game_le g mode A).trans ?_
  rw [avg_evalAt, prEvent_implR_eq]
  simp only [game, runO_bind, runO_liftM, bind_map_left, runO_map]
  refine prEvent_bind_le_of_forall_le _ _ _ fun S => ?_
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz => ?_
  refine le_trans ?_ (inner mode A S hA hz)
  simp only [map_bind, Functor.map_map]
  refine prEvent_bind_mono_of_support _ _ _ fun sec _ => ?_
  exact le_rfl

end BonsaiProof.Compression.Joint
