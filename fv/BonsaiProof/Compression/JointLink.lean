import BonsaiProof.Compression.JointReal
import BonsaiProof.Compression.JointSigner
import BonsaiProof.Compression.OpenBad

/-!
# Both hidden-input events under a fixed compression table
-/
open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Joint

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots BonsaiProof.ROM
  BonsaiProof.StandardModel.Fors BonsaiSpec.Security.Compression

abbrev Data := (Address → Vector UInt8 64) × Memo

variable (g : Table) (mode : Mode) (A : Security.Compression.Adversary) (S : Node)
  (secO : LIdx → Node) (T : Address → Node) (sib : Address → Vector UInt8 64)

noncomputable def setup (ys : List Node) : OracleComp xwSpec Data := do
  let b ← liftW (liftM ($ᵗ (Address → Vector UInt8 64) : ProbComp _))
  let r ← simulateQ (sigW S) ((simulateQ memoImpl (prepare mode (leafOfYs ys) b)).run fun _ => none)
  pure (b,r.2)

noncomputable def stage (ys : List Node) (w : Data) :=
  stage2O (rootX mode S (fun _ => zeroNode, w))
    (signer mode S w.1 w.2 (leafOfYs ys)) mode A S

noncomputable def program := phases chals (setup mode S) (stage mode A S)
noncomputable def runX := phasesX secO S chals (setup mode S) (stage mode A S)

def Success (z : Output Stage2Out) : Prop :=
  WinC S z.1.2.2.2 z.2.1 ∨
    ∃ j, z.2.2 j = some false ∧ lookupF z.1.2.2.2 S (leafAddrs.get j) (secO j) ≠ none

theorem mix_sec : Wots.mix (secOf secO T) T = secOf secO T := by
  funext a
  unfold Wots.mix
  split
  · rename_i h
    have e := congrFun (otsOnly_secOf secO T) a
    simpa [otsOnly, h] using e.symm
  · rfl

/-- A mark of none cannot witness the FORS event. -/
def blocked (m : OMarks LIdx) : OSet := fun i => decide (m i ≠ some false)

theorem marked (sec : Address → Node)
    (hs : ∀ i, secO i = sec (secAddr (leafAddrs.get i))) (pk : Bytes) :
    (fun z => (z.1, (z.2.1, blocked z.2.2))) <$>
        (forgeRun unifS (hashesAt g) (sgnTw g mode S secO sec sib) pk (stdAdv g A)).run
          (∅, fun _ => some false) =ᵈ
      (forgeRun unifS (hashesAt g) (sgnMid (hashesAt g) mode S sec sib) pk (stdAdv g A)).run
        (∅, fun _ => false) := by
  refine Itsr.forgeRun_intertwine (hashesAt g) (sgnTw g mode S secO sec sib)
    (sgnMid (hashesAt g) mode S sec sib) (fun st => (st.1, blocked st.2))
    (fun st => ∀ i, st.2 i ≠ none) ?_
    (fun M st hst z hz => sgnTw_marks g mode S secO sec hs sib M st hst z hz) pk (stdAdv g A)
    (∅, fun _ => some false) (fun _ => by simp)
  rintro M ⟨c,m⟩ hm
  rw [sgnTw_run g mode S secO sec hs sib M c m hm, Functor.map_map, sgnMid, StateT.run_mk]
  dsimp only
  apply (show ∀ {x y : ProbComp (Option Bytes × prfSpec.QueryCache × OSet)}, x = y → x =ᵈ y from
    fun {_ _} h => h ▸ EvalDistEq.rfl)
  congr 1
  funext w
  congr 2
  funext i
  by_cases h : opensAt (hashesAt g) mode S sec sib M w.1 i = true <;> simp [blocked,h]

theorem stage_eq (memo : Memo) (sec : Address → Node)
    (hm : ∀ p, Counts.InHypertree p →
      memo p = some (honestAns (hk (hashesAt g) S sec sib) (seeds0 mode S) p))
    (hn : ¬ ∃ p : Position, Live (seeds0 mode S) p ∧
      Honest.counter (hk (hashesAt g) S sec sib) (seeds0 mode S) p = none) :
    simulateQ (opRealG g S secO) (stage2O (rootX mode S (fun _ => zeroNode,sib,memo))
      (signer mode S sib memo (leafOf (hashesAt g) S sec)) mode A S) =
    simulateQ (opRealG g S secO) (stage2O (root3X mode S (otsOnly sec) sib)
      (sgnOX mode S (otsOnly sec) sib (leafOf (hashesAt g) S sec)) mode A S) := by
  have er : simulateQ (evalAt g) (rootX mode S (fun _ => zeroNode,sib,memo)) =
      simulateQ (evalAt g) (root3X mode S (otsOnly sec) sib) := by
    rw [simulateQ_evalAt_rootX, simulateQ_evalAt_root3X,
      rootOf_eq _ _ _ _ sec _ _ hm hn]
    exact congrArg (fun n => (pure n : ProbComp Node)) (rootOf_otsOnly (hashesAt g) mode S sec sib).symm
  unfold stage2O
  rw [simulateQ_bind, simulateQ_bind, opRealG_liftO, opRealG_liftO, er]
  refine bind_congr fun r => ?_
  have es : (fun M => StateT.mapHom (simulateQ' (opRealG g S secO))
      (signer mode S sib memo (leafOf (hashesAt g) S sec) r M)) =
      fun M => StateT.mapHom (simulateQ' (opRealG g S secO))
        (sgnOX mode S (otsOnly sec) sib (leafOf (hashesAt g) S sec) r M) :=
    funext fun M => StateT.ext fun c => eval_signer mode S sib memo sec g hm hn secO r M c
  rw [simulateQ_bind, simulateQ_bind, ← simulateQ'_apply, ← StateT.run_mapHom, map_forgeRunC,
    es, ← map_forgeRunC, StateT.run_mapHom]

noncomputable abbrev eager :=
  eagerRunW (hashesAt g) S T (body (hashesAt g) mode (secOf secO T) sib)
    (fun _ => none) ([],[]) (fun _ => none)

noncomputable def finalRun : ProbComp (Output Stage2Out) :=
  let e := eager g mode S secO T sib
  (fun z => (z.1,e.2.2,z.2)) <$>
    (simulateQ (opRealG g S secO)
      (stage mode A S (chalVals g S secO) (sib,e.2.1.1))).run (fun _ => some false)

/-- Compare the union on a single run of the adversary. On exhausted paths
the event is empty. Otherwise the memo supplies every chain read and the
marks record exactly which leaves remain unopened. -/
theorem point_le :
    Pr{let z ← advRun (hashesAt g) mode (stdAdv g A) S (secOf secO T) sib}[
      HiddenEv (hashesAt g) mode (outcomeOf (hashesAt g) mode S (secOf secO T) sib z)] ≤
      Pr{let z ← finalRun g mode A S secO T sib}[Success S secO z] := by
  set H := hashesAt g
  set sec := secOf secO T
  by_cases hn : ∃ p : Position, Live (seeds0 mode S) p ∧
      Honest.counter (hk H S sec sib) (seeds0 mode S) p = none
  · exact (prEvent_eq_zero_iff _ _ |>.mpr (fun z _ h => h.2 hn)).le.trans zero_le
  have hmix : Wots.mix sec T = sec := mix_sec secO T
  obtain ⟨hm, hmem, -, -⟩ := body_honest H mode S T sec sec sib (fun _ _ => rfl)
    (fun p c => by rw [← hmix]; exact Wots.mix_otsSecret sec T p c) hn
  have he := eagerRunW_fst H S T (body H mode sec sib) (fun _ => none) ([],[]) (fun _ => none)
  let e := eager g mode S secO T sib
  have hm' : ∀ p, Counts.InHypertree p → e.2.1.1 p =
      some (honestAns (hk H S sec sib) (seeds0 mode S) p) := by
    intro p hp
    exact (congrFun (congrArg Prod.snd he.1) p).trans (hm p hp)
  have hdev := (Fors.data_evalDistEq H mode (stdAdv g A) S sec sib).prEvent_eq
    (fun d => HiddenEv H mode (Itsr.dataO H mode d))
  rw [prEvent_map, prEvent_map] at hdev
  refine hdev.le.trans ?_
  let pk := PublicKey.encode ⟨S, Itsr.rootOf H mode S sec sib⟩
  have hmid := (forgeRun_sgnF_mid H mode S sec sib pk (stdAdv g A)).trans
    (marked g mode A S secO sib sec (secOf_secAddr secO T) pk).symm
  have hprob := hmid.prEvent_eq fun z =>
    WinC S (vtr H mode S sec sib z.1) e.2.2 ∨ WinQS H mode S sec sib z
  rw [prEvent_map, prEvent_map] at hprob
  refine le_trans ?_ (hprob.le.trans ?_)
  · refine prEvent_mono_of_support _ _ _ fun z hz h => ?_
    rcases h.1 with h | h
    · left
      have hi := invEW_run H S T (body H mode sec sib) _ _ _ (invEW_init H S T)
      have hw := winC_of_hidden H mode S sec T sib e.2.1.2 e.2.2
      rw [hmix] at hw
      refine hw ?_ hi.2 (z.1,z.2.1) h
      intro p hp
      exact (show e.2.1.2 = _ from he.2).symm ▸ (hmem p hp)
    · exact Or.inr (winQS_of_unrevealed H mode S sec sib z
        (Fors.forgeRun_sgnF_inv H mode (stdAdv g A) S sec sib _ z hz) h)
  · unfold finalRun stage
    dsimp only
    rw [leafOfYs_chalVals g S secO T, stage_eq g mode A S secO sib _ sec hm' hn,
      run_opRealG_stage2O, rootOf_otsOnly, prEvent_map, prEvent_map]
    refine prEvent_mono_of_support _ _ _ fun z _ h => ?_
    rcases h with h | ⟨i,hb,heq⟩
    · exact .inl h
    · refine .inr ⟨i, by simpa [blocked] using hb, ?_⟩
      rw [← (show secO i = sec (secAddr (leafAddrs.get i)) from secOf_secAddr secO T i)] at heq
      exact ne_of_eq_of_ne heq (Option.some_ne_none _)

theorem eval_run :
    simulateQ (evalAt g) (runX mode A S secO) =ᵈ (do
      let T ← ($ᵗ (Address → Node) : ProbComp _)
      let sib ← ($ᵗ (Address → Vector UInt8 64) : ProbComp _)
      finalRun g mode A S secO T sib) := by
  refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_bind_swap _ _ _)
  simp only [runX, phasesX, simulateQ_bind, evalAt_run_opReal, run_opRealG_chals,
    pure_bind, evalAt_run_wkReal, setup, StateT.run_bind, run_wkRealG_liftW,
    simulateQ_evalAt_liftM, bind_map_left, simulateQ_pure, StateT.run_pure, bind_assoc,
    simulateQ_map]
  refine EvalDistEq.bind_right _ fun b => ?_
  have h := lazy_eagerW g S (prepare mode (leafOfYs (chalVals g S secO)) b)
    (fun _ => none) ([],[]) ((fun _ => none, fun _ => false) : WMarks) fun _ _ _ _ => ⟨rfl,rfl⟩
  refine EvalDistEq.trans ?_ ((h.bind_left fun z : (PUnit × Memo) × NCells =>
    (fun y => (y.1,z.2,y.2)) <$> (simulateQ (opRealG g S secO)
      (stage mode A S (chalVals g S secO) (b,z.1.2))).run (fun _ => some false)).trans ?_)
  · rw [bind_map_left]
    exact EvalDistEq.rfl
  · rw [bind_assoc]
    refine EvalDistEq.bind_right _ fun t => ?_
    rw [pure_bind]
    have e := prepare_eq (hashesAt g) S t mode (secOf secO t) b
    rw [← leafOfYs_chalVals g S secO t] at e
    rw [e]
    exact EvalDistEq.rfl

noncomputable def game : OracleComp xSpec (Node × (LIdx → Node) × Output Stage2Out) := do
  let S ← liftM ($ᵗ Node : ProbComp _)
  let _ ← probe S
  let secO ← liftM ($ᵗ (LIdx → Node) : ProbComp _)
  (fun u => (S, secO, u)) <$> runX mode A S secO

theorem game_le :
    Pr{let z ← game3 (hashesAt g) mode (stdAdv g A)}[HiddenEv (hashesAt g) mode z] ≤
      Pr{let z ← simulateQ (evalAt g) (game mode A)}[Success z.1 z.2.1 z.2.2] := by
  rw [game3_eq_run]
  simp only [game, simulateQ_bind, simulateQ_evalAt_liftM, simulateQ_evalAt_probe,
    pure_bind, simulateQ_map]
  refine prEvent_bind_le_bind _ _ _ _ _ fun S _ => ?_
  rw [← (secOf_evalDistEq _).prEvent_eq]
  refine prEvent_bind_le_bind _ _ _ _ _ fun secO _ => ?_
  rw [prEvent_map, (eval_run g mode A S secO).prEvent_eq]
  refine prEvent_bind_le_bind _ _ _ _ _ fun T _ =>
    prEvent_bind_le_bind _ _ _ _ _ fun sib _ => ?_
  rw [prEvent_map]
  exact point_le g mode A S secO T sib

end BonsaiProof.Compression.Joint
