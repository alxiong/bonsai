import BonsaiProof.Compression.JointVerify
import BonsaiProof.Compression.OpenReal

/-!
# Reusing the WOTS passes with challenged FORS leaves

The collection interface is the only place where the first stage evaluates F.
Substitute the supplied leaves there. Under a fixed table this preserves the memo
and the actual chain cells. The auxiliary record of collection queries can change.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Joint

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots BonsaiProof.ROM
  BonsaiProof.StandardModel.Fors BonsaiSpec.Security.Compression

def redirect (leaf : Address → Node) : QueryImpl SigSpec (OracleComp SigSpec) where
  toFun
    | .inl q => signQ q.1 q.2
    | .inr (.F A _) => pure (leaf A)
    | .inr q => collQ q

/-- Pack the bottom tree and leaf indices into the index used by the FORS challenges. -/
theorem bottom {p : Position} (hp : Counts.InHypertree p) (hl : p.layer = 0) :
    ∃ J, p = position 0 J := by
  obtain ⟨l, t, x⟩ := p
  change l = 0 at hl
  subst l
  have ht : t.toNat < 2 ^ Counts.treeBits 0 := hp.1
  have hx : x.toNat < 2 ^ height 0 := hp.2
  refine ⟨(t.toNat * 2 ^ height 0 + x.toNat).toUInt32, ?_⟩
  simp only [position, Position.mk.injEq, true_and]
  constructor <;> apply UInt32.toNat_inj.mp
  · rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.toUInt32, UInt32.toNat_ofNat']
    change t.toNat = (t.toNat * 2 ^ height 0 + x.toNat) % 2 ^ 32 / 2 ^ height 0
    norm_num [Counts.treeBits, height] at ht hx ⊢
    omega
  · rw [UInt32.toNat_mod, Nat.toUInt32, UInt32.toNat_ofNat']
    change x.toNat = (t.toNat * 2 ^ height 0 + x.toNat) % 2 ^ 32 % 2 ^ height 0
    norm_num [Counts.treeBits, height] at ht hx ⊢
    omega

abbrev Core := Memo × NCells

variable (H : Hashes Id) (S : Node) (T : Address → Node)

noncomputable def silent : QueryImpl SigSpec (StateT Core Id) :=
  ⟨fun t => fun s => Prod.map id (fun z => (z.1.1, z.2))
    (((eagerHW H S T t).run ((s.1, ([], [])), s.2)).run)⟩

/-- Erasing the auxiliary log leaves the memo and chain cells unchanged. -/
theorem silent_run {α : Type} (x : OracleComp SigSpec α) (memo : Memo) (r : Rec) (c : NCells) :
    Prod.map id (fun z => (z.1.1, z.2)) (eagerRunW H S T x memo r c) =
      ((simulateQ (silent H S T) x).run (memo, c)).run := by
  have h := OracleComp.map_run_simulateQ_eq_of_query_map_eq (eagerHW H S T)
    (silent H S T) (fun z => (z.1.1, z.2)) (by
      rintro (⟨p,V⟩ | q) ⟨⟨m,r⟩,c⟩
      · simp only [silent, eagerHW, StateT.run]
        cases m p <;> rfl
      · rfl) x ((memo,r),c)
  exact h

noncomputable abbrev readAt := simulateQ' (silent H S T)
noncomputable abbrev supplied (leaf : Address → Node) :=
  (readAt H S T).comp (simulateQ' (redirect leaf))

theorem same_hq (leaf : Address → Node) (sib : Address → Vector UInt8 64) :
    (hq H sib).map (supplied H S T leaf) = (hq H sib).map (readAt H S T) := by
  unfold Hashes.map
  congr 1
  funext p
  cases p <;> simp only [hq] <;> try split
  all_goals simp only [supplied, MonadHom.comp_apply, collQ, simulateQ_spec_query, redirect]
  all_goals rfl

theorem same_node (mode : Mode) (sec : Address → Node) (sib : Address → Vector UInt8 64)
    (n : ℕ) {p : Position} (hp : Counts.InHypertree p) :
    supplied H S T (leafOf H S sec)
      (Cells.signedNode (hq H sib) (peekCells (fun _ => zeroNode) n) (seeds0 mode zeroNode) p) =
    readAt H S T (Cells.signedNode (hq H sib) (peekCells sec n) (seeds0 mode zeroNode) p) := by
  rw [map_cells_signedNode, map_cells_signedNode, same_hq]
  let C := (peekCells sec n).map (readAt H S T)
  let C' := (peekCells (fun _ => zeroNode) n).map (supplied H S T (leafOf H S sec))
  let K := (hq H sib).map (readAt H S T)
  let k := seeds0 mode zeroNode
  have hc : ∀ p i, C'.chainValue p i chainSteps = C.chainValue p i chainSteps := by
    intro q i
    simp only [C, C', Cells.map, peekCells, supplied, MonadHom.comp_apply]
    split <;> simp only [signQ, redirect, simulateQ_map, simulateQ_spec_query, simulateQ_pure]
  have hx := Cells.xmssRoot_congr (C := C) (C' := C') (k := k) (k' := k)
    (PubSim.refl K k.S k.skPrf) rfl rfl rfl hc
  change Cells.signedNode K C' k p = Cells.signedNode K C k p
  unfold Cells.signedNode
  split
  · rename_i hl
    obtain ⟨J, rfl⟩ := bottom hp hl
    have hl' : ∀ x, x < forsTrees * 2 ^ forsHeight →
        C'.forsLeaf (position 0 J) x = C.forsLeaf (position 0 J) x := by
      intro x h
      simp only [C, C', Cells.map, peekCells, supplied, MonadHom.comp_apply, collQ,
        simulateQ_spec_query, redirect, simulateQ_pure,
        leafOf_eq H S sec (forsNode_mem_leafAddrs J h)]
      rfl
    have ht := Cells.forsTree_congr_at (k := k) (C := C) (C' := C')
      (PubSim.refl K _ _) _ hl'
    simp only [Cells.forsSign_fst, ht]
    have hs : ∀ p x, (fun _ => ()) <$> C'.forsSecret p x =
        (fun _ => ()) <$> C.forsSecret p x := by
      simp only [C, C', Cells.map, peekCells, MonadHom.mmap_pure, simulateQ_pure, map_pure, implies_true]
    simp only [hs]
  · exact hx _ _
  · exact hx _ _

variable (mode : Mode) (sec : Address → Node) (sib : Address → Vector UInt8 64)

theorem same_pass (n : ℕ) :
    supplied H S T (leafOf H S sec) (Wots.pass H mode (fun _ => zeroNode) sib n) =
      readAt H S T (Wots.pass H mode sec sib n) := by
  unfold Wots.pass
  suffices ∀ l : List Position, (∀ p ∈ l, Counts.InHypertree p) →
      supplied H S T (leafOf H S sec) (l.forM (passStep H mode (fun _ => zeroNode) sib n)) =
        readAt H S T (l.forM (passStep H mode sec sib n)) from
    this keys fun _ => inHypertree_of_mem_keys
  intro l
  induction l with
  | nil => intro; simp
  | cons p l ih =>
    intro hp
    have he : supplied H S T (leafOf H S sec) (passStep H mode (fun _ => zeroNode) sib n p) =
        readAt H S T (passStep H mode sec sib n p) := by
      unfold passStep
      split
      · rw [MonadHom.mmap_bind, MonadHom.mmap_bind, same_node H S T mode sec sib n
          (hp p List.mem_cons_self)]
        refine bind_congr fun V => ?_
        rw [MonadHom.mmap_bind, MonadHom.mmap_bind]
        simp only [supplied, MonadHom.comp_apply, signQ, simulateQ_spec_query, simulateQ_pure]
        rfl
      · simp
    change supplied _ _ _ _ (passStep _ _ _ _ _ _ >>= fun _ => l.forM _) =
      readAt _ _ _ (passStep _ _ _ _ _ _ >>= fun _ => l.forM _)
    rw [MonadHom.mmap_bind, MonadHom.mmap_bind, he]
    exact bind_congr fun _ => ih fun q h => hp q (List.mem_cons_of_mem _ h)

noncomputable def prepare (mode : Mode) (leaf : Address → Node)
    (sib : Address → Vector UInt8 64) :=
  simulateQ (redirect leaf) (body hash₀ mode (fun _ => zeroNode) sib)

/-- The ordinary WOTS passes see the same leaves when read from the challenge vector. -/
theorem prepare_eq :
    projE (eagerRunW H S T (prepare mode (leafOf H S sec) sib)
      (fun _ => none) ([], []) (fun _ => none)) =
    projE (eagerRunW H S T (body H mode sec sib) (fun _ => none) ([], []) (fun _ => none)) := by
  have h : supplied H S T (leafOf H S sec) (body H mode (fun _ => zeroNode) sib) =
      readAt H S T (body H mode sec sib) := by
    unfold body
    simp only [MonadHom.mmap_bind, same_pass, simulateQ_bind]
  rw [prepare, body_congrW H hash₀]
  let f : PUnit × Core → (PUnit × Memo) × NCells := fun z => ((z.1,z.2.1),z.2.2)
  apply congrArg f
    (Eq.trans (silent_run H S T _ _ _ _) (Eq.trans _ (silent_run H S T _ _ _ _).symm))
  exact congrArg (fun y : StateT Core Id PUnit => (y.run (fun _ => none, fun _ => none)).run) h

end BonsaiProof.Compression.Joint
