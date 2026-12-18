import BonsaiProof.Compression.JointLink

/-! # The charged calls in the joint experiment -/
open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Joint

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots BonsaiProof.ROM
  BonsaiProof.StandardModel.Fors BonsaiSpec.Security.Compression

open BonsaiSpec.Concrete.Blake2

noncomputable def pull {m : Type → Type} [Monad m] [LawfulMonad m]
    (F : m →ᵐ OracleComp Program) : Budget m where
  B n x := budget.B n (F x)
  pure' x := by rw [MonadHom.mmap_pure]; exact budget.pure' _
  bind' h hf := by rw [MonadHom.mmap_bind]; exact budget.bind' h hf
  mono hnk h := budget.mono hnk h

noncomputable def bx := pull ((simulateQ' embed).comp (simulateQ' rhoO))
noncomputable def bo := pull ((simulateQ' embO).comp (simulateQ' wrapO))
noncomputable def bw := pull ((simulateQ' embW).comp (simulateQ' wrapW))

variable {α : Type}

theorem O_lift (x : OracleComp xSpec α) : O (liftO x) = ordinary x := by
  have h : simulateQ wrapO (liftO x) =
      (liftM (simulateQ rhoO x) : OracleComp (ooSpec LIdx Node) α) := by
    have e := QueryImpl.simulateQ_liftM_eq_of_query wrapO
      (⟨fun t => liftM (rhoO t)⟩ : QueryImpl xSpec (OracleComp (ooSpec LIdx Node)))
      (fun t => simulateQ_spec_query _ (Sum.inl t)) x
    exact e.trans (simulateQ_natural rhoO (MonadHom.ofLift (OracleComp oSpec)
      (OracleComp (ooSpec LIdx Node))) x).symm
  rw [O, h]
  exact QueryImpl.simulateQ_liftM_eq_of_query embO embed
    (fun t => simulateQ_spec_query _ (Sum.inl t)) _

theorem freeO {x : OracleComp xSpec α} (h : bx.B 0 x) : bo.B 0 (liftO x) := by
  change budget.B 0 (O _)
  rw [O_lift]
  exact h

theorem freeW {x : OracleComp xSpec α} (h : bx.B 0 x) : bw.B 0 (liftW x) := by
  have e : W (liftW x) = ordinary x := by
    rw [W, simulateQ_wrapW_liftW]
    exact QueryImpl.simulateQ_liftM_eq_of_query embW embed
      (fun t => simulateQ_spec_query _ (Sum.inl t)) _
  change budget.B 0 (W _)
  rw [e]
  exact h

theorem freeSample (x : ProbComp α) : bx.B 0 (liftM x : OracleComp xSpec α) := by
  induction x using OracleComp.inductionOn with
  | pure a => rw [liftM_pure]; exact bx.pure' _
  | query_bind t k ih =>
    rw [liftM_bind]
    exact bx.zero_bind (budget_unif t) ih

def Good (p : Point) := SafePt (udShape chainK) p ∧ SafePt fShape p

theorem freeHon (p : Point) (hp : Good p) : bx.B 0 (honQ p) := by
  change budget.B 0 (ordinary (honQ p))
  rw [ordinary, honQ, simulateQ_spec_query]
  obtain ⟨hw,ho⟩ := hp
  unfold SafePt at hw ho
  change budget.B 0 (simulateQ embed (tagged true ((Hashes.compression :
    Hashes (OracleComp Security.Compression.gameSpec)).query p)))
  generalize (Hashes.compression : Hashes (OracleComp Security.Compression.gameSpec)).query p = y at *
  induction y using OracleComp.inductionOn with
  | pure a => simp only [tagged, simulateQ_pure]; exact budget.pure' _
  | query_bind t k ih =>
    simp only [tagged, simulateQ_bind, simulateQ_spec_query] at hw ho ⊢
    rcases t with n | x
    · change AllQueriesSatisfy (liftM (oSpec.query (.inl n)) >>= _) _ at hw ho
      rw [allQueriesSatisfy_query_bind_iff] at hw ho
      exact budget.zero_bind (budget_unif n) fun a => ih a (hw.2 a) (ho.2 a)
    · change AllQueriesSatisfy (liftM (oSpec.query (.inr (true,x))) >>= _) _ at hw ho
      rw [allQueriesSatisfy_query_bind_iff] at hw ho
      refine budget.zero_bind ?_ fun a => ih a (hw.2 a) (ho.2 a)
      change budget.B 0 (simulateQ embed (liftM (oSpec.query (.inr (true,x))) : OracleComp oSpec _))
      simp only [simulateQ_spec_query, embed, budget]
      refine (isQueryBoundP_query_iff _ _ _).2 fun h => ?_
      simp [charged, hw.1 x rfl, ho.1 x rfl] at h

theorem roles (S : Node) : PublicRoles Good S :=
  ⟨fun A V c => ⟨safePtU_G S A V c, safePtF_call _ fun _ _ _ e => by cases e⟩,
   fun A L R => ⟨safePtU_H S A L R, safePtF_call _ fun _ _ _ e => by cases e⟩,
   fun p h => ⟨safePt_blake2b udShape_blake2b p h, safePt_blake2b fShape_blake2b p h⟩⟩

variable (mode : Mode) (S : Node) (sib : Address → Vector UInt8 64) (memo : Memo)
  (leaf : Address → Node)

theorem freeRoot : bx.B 0 (rootX mode S (fun _ => zeroNode,sib,memo)) := by
  let K := hkX S (fun _ => zeroNode) sib
  let C := cells S memo (fun _ => zeroNode) (fun _ => zeroNode)
  have e : rootX mode S (fun _ => zeroNode,sib,memo) =
      Cells.xmssRoot (guardS Good K) C (seeds0 mode S) 2 0 :=
    (Cells.xmssRoot_congr (k := seeds0 mode S) (k' := seeds0 mode S)
      (C := memoCellsM hashesX S (fun _ => zeroNode) memo) (C' := C)
      (pubSim_guardS (roles S) K _) rfl rfl rfl (fun _ _ => rfl) 2 0).symm
  rw [e]
  exact bx.cells (fun n _ H C => Cells.xmssRoot H C (seeds0 mode S) 2 0)
    (fun G => map_cells_xmssRoot _ _ _ _ _ _) _ _
    (bx.guardS _ (bx.hkX freeHon S _ sib (roles S))) (fun _ _ _ => bx.pure' _)
    (fun _ _ => bx.pure' _) (fun _ _ => bx.pure' _)

theorem freeCompute (root : Node) (fs : Address → Node) (R : Node) (D : Vector UInt8 64) :
    bx.B 0 (compute mode S sib memo leaf root fs R D) := by
  unfold compute
  refine bx.map _ ?_
  let C := cells S memo leaf fs
  rw [← Cells.detailTail_congr_at (C := C) (C' := C) _ 0 R D
    (pubSim_guardS (roles S) (hkX S (fun _ => zeroNode) sib) _)
    (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)]
  exact bx.cells (fun n _ H C => Cells.detailTail H C (keyOf (seeds0 mode S) root) 0 R D)
    (fun G => map_cells_detailTailO (simulateQ' G) hcHashes hcCells _ 0 R D) _ _
    (bx.guardS _ (bx.hkX freeHon S _ sib (roles S))) (fun _ _ _ => bx.pure' _)
    (fun _ _ => bx.pure' _) (fun _ _ => bx.pure' _)

theorem freeDigest (R : Node) (pk : PublicKey) (M : Bytes) :
    bx.B 0 (messageDigest hashesX R pk M) := by
  unfold messageDigest
  exact bx.zero_bind (freeHon _ ((roles pk.S).other _ fun _ _ e => by cases e))
    fun _ => freeHon _ ((roles pk.S).other _ fun _ _ e => by cases e)

theorem freeSearch (pk : PublicKey) (M : Bytes) :
    (bx.stateT prfSpec.QueryCache).B 0 (searchX mode S pk M) := by
  unfold searchX
  generalize (2 ^ 32 : ℕ) = n
  generalize (0 : UInt32) = c
  induction n generalizing c with
  | zero => exact (bx.stateT _).pure' _
  | succ n ih =>
    rw [searchFrom]
    refine (bx.stateT _).zero_bind ?_ fun r => ?_
    · refine (bx.stateT _).zero_bind (bx.withCaching _ (fun t => freeSample _) _) fun v => ?_
      exact bx.stateT_liftM (bx.map _ (freeDigest _ _ _))
    · split
      · exact (bx.stateT _).pure' _
      · exact ih _

theorem freeOpen (k : ℕ) : bo.B 0 (openN k) := by
  unfold openN
  split
  · rename_i h
    change budget.B 0 (O (liftM (xoSpec.query (.inr (.inr ⟨k,h⟩))) : OracleComp xoSpec _))
    simp only [O, simulateQ_spec_query, wrapO, embO, budget]
    exact (isQueryBoundP_query_iff _ _ _).2 fun h => by cases h
  · exact bo.pure' _

theorem freeSign (root : Node) (M : Bytes) (c : prfSpec.QueryCache) :
    bo.B 0 ((signer mode S sib memo leaf root M).run c) := by
  unfold signer signFrom
  rw [StateT.run_mk]
  refine bo.zero_bind (freeO (freeSearch mode S _ _ c)) fun w => ?_
  split
  · exact bo.pure' _
  · refine bo.map _ ?_
    unfold tailFrom
    refine bo.zero_bind (freeO (freeDigest _ _ _)) fun D =>
      bo.zero_bind (freeO (freeCompute mode S sib memo leaf _ _ _ _)) fun d => ?_
    split
    · exact bo.zero_bind (safeO_mapM _ (fun _ => freeOpen _) _) fun _ =>
        freeO (freeCompute mode S sib memo leaf _ _ _ _)
    · exact bo.pure' _

theorem freeWalkQ (t : wnSpec.Domain) :
    bw.B 0 (liftM (xwSpec.query (.inr t)) : OracleComp xwSpec _) := by
  change budget.B 0 (W (liftM (xwSpec.query (.inr t)) : OracleComp xwSpec _))
  rcases t with a | a | a <;>
    simp only [W, wrapW, embW, simulateQ_spec_query, simulateQ_map, budget, isQueryBoundP_map_iff]
  all_goals exact (isQueryBoundP_query_iff _ _ _).2 fun h => by cases h

theorem freeWalk (i : Chain) (b : ℕ) : bw.B 0 (walkW i b) := by
  let rec hmk : ∀ n, bw.B 0 (mkUpTo i n)
    | 0 => bw.pure' _
    | n+1 => bw.zero_bind (hmk n) fun _ => freeWalkQ _
  let rec hpub : ∀ j x n, bw.B 0 (pubFrom i j x n)
    | _, _, 0 => bw.pure' _
    | j, _, n+1 => bw.zero_bind (freeWalkQ _) fun y => hpub (j+1) y n
  exact bw.zero_bind (hmk _) fun _ => bw.zero_bind (freeWalkQ _) fun _ =>
    bw.zero_bind (hpub _ _ _) fun _ => bw.pure' _

theorem freeVector : ∀ {n : ℕ} (f : Fin n → OracleComp xwSpec α), (∀ i, bw.B 0 (f i)) →
    bw.B 0 (Vector.ofFnM f)
  | 0, f, _ => by rw [Vector.ofFnM_zero]; exact bw.pure' _
  | n+1, f, h => by
    rw [Vector.ofFnM_succ]
    exact bw.zero_bind (freeVector (fun i => f i.castSucc) fun _ => h _)
      fun _ => bw.zero_bind (h (Fin.last n)) fun _ => bw.pure' _

theorem freeCtr (p : Position) (V : Node) : ∀ l, bx.B 0 (findCtrX S p V l)
  | [] => bx.pure' _
  | r :: rs => bx.zero_bind (freeHon _ ((roles S).G _ _ _)) fun y => by
      split
      · exact bx.pure' _
      · exact freeCtr p V rs

noncomputable def bs (S : Node) : Budget (OracleComp SigSpec) where
  B n x := bw.B n (simulateQ (sigW S) x)
  pure' x := by rw [simulateQ_pure]; exact bw.pure' _
  bind' h hf := by rw [simulateQ_bind]; exact bw.bind' h hf
  mono hnk h := bw.mono hnk h

theorem bs_iff (x : OracleComp SigSpec α) :
    (bs S).B 0 x ↔ bw.B 0 (simulateQ (sigW S) x) := Iff.rfl

attribute [local irreducible] bs bw bx
theorem freeSig (p : Position) (V : Node) : (bs S).B 0 (signQ p V) := by
  rw [bs_iff]
  rw [signQ, simulateQ_spec_query]
  simp only [sigW]
  generalize counters = l
  refine bw.zero_bind (freeW (freeCtr S p V _)) fun w => ?_
  cases w
  · exact bw.pure' _
  · rename_i ry
    refine bw.zero_bind ?_ fun _ => bw.pure' _
    apply freeVector
    intro i
    apply freeWalk

theorem freePrepare (m : Memo) :
    (bs S).B 0 ((simulateQ memoImpl (prepare mode leaf sib)).run m) := by
  suffices ((bs S).stateT Memo).B 0 (simulateQ memoImpl (prepare mode leaf sib)) from this m
  rw [prepare, ← QueryImpl.simulateQ_compose]
  refine ((bs S).stateT Memo).simulateQ_zero _ (fun t => ?_) _
  rw [QueryImpl.apply_compose]
  rcases t with ⟨p,V⟩ | (⟨a,x⟩ | ⟨a,v,c⟩ | ⟨a,l,r⟩ | ⟨a,X⟩)
  · intro m
    simp only [redirect, signQ, simulateQ_spec_query, memoImpl, StateT.run]
    split
    · exact (bs S).pure' _
    · exact (bs S).map (fun a => (a, Function.update m p (some a))) (freeSig S p V)
  · simp only [redirect, simulateQ_pure]
    exact ((bs S).stateT _).pure' _
  all_goals
    intro m
    simp only [redirect, collQ, simulateQ_spec_query, memoImpl, StateT.run]
    refine (bs S).map _ ?_
    rw [bs_iff]
    rw [simulateQ_spec_query]
    simp only [sigW, evalQX]
    apply freeW
  · exact freeHon _ ((roles S).G a v c)
  · exact freeHon _ ((roles S).H a l r)
  · exact bx.map first20 (freeHon (Call.T S a X).point ((roles S).other _ fun _ _ e => by cases e))

theorem freeSetup (ys : List Node) : bw.B 0 (setup mode S ys) := by
  unfold setup
  refine bw.zero_bind (freeW (freeSample ($ᵗ (Address → Vector UInt8 64) : ProbComp _))) fun b => ?_
  refine bw.zero_bind ?_ fun _ => bw.pure' _
  rw [← bs_iff]
  exact freePrepare mode S b (leafOfYs ys) (fun _ => none)

theorem freeChals : bo.B 0 chals := by
  refine safeO_mapM _ (fun i => ?_) _
  change budget.B 0 (O (chalO i))
  simp only [O, chalO, simulateQ_spec_query, wrapO, embO, simulateQ_map, budget,
    isQueryBoundP_map_iff]
  exact (isQueryBoundP_query_iff _ _ _).2 fun h => by cases h

end BonsaiProof.Compression.Joint
