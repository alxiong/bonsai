import BonsaiProof.Compression.JointVerify
import BonsaiProof.Compression.OpenReal

/-!
# Running the two interfaces on one lazy table

Each phase preserves the other phase's private state. The compression cache
passes through both phases. Only the bookkeeping log is discarded.
-/
open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Joint

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Security BonsaiSpec.Security.Notions
  BonsaiProof.Scheme BonsaiProof.Generic BonsaiProof.Generic.Wots BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Collection BonsaiProof.StandardModel.Wots BonsaiProof.ROM
  BonsaiProof.StandardModel.Fors BonsaiSpec.Security.Compression

open BonsaiSpec.Concrete.Blake2

variable {α : Type} (cv : Vector UInt32 8) (sec : LIdx → Node)

def embO : QueryImpl (ooSpec LIdx Node) (OracleComp Program) :=
  ⟨fun t => match t with
    | .inl t => embed t
    | .inr i => liftM (Program.query (.inr (.inr i)))⟩

def embW : QueryImpl (owSpec Chain) (OracleComp Program) :=
  ⟨fun t => match t with
    | .inl t => embed t
    | .inr i => liftM (Program.query (.inr (.inl i)))⟩

def O (x : OracleComp xoSpec α) := simulateQ embO (simulateQ wrapO x)
def W (x : OracleComp xwSpec α) := simulateQ embW (simulateQ wrapW x)

abbrev Private := (cellSpec Chain).QueryCache × (Chain × ℕ → Bool)
abbrev Both := WState Chain × OMarks LIdx

def putO (d : Private) (s : OCache × OMarks LIdx) : Both :=
  (((⟨s.1.cache, []⟩, d.1), d.2), s.2)

def putW (m : OMarks LIdx) (s : WState Chain) : Both :=
  (((⟨s.1.1.cache, []⟩, s.1.2), s.2), m)

noncomputable abbrev actual := shared (wkPt cv) chainSteps (ptO cv) sec

theorem erase_peek (s : OCache) (x : Input UInt32) :
    (fun z => (z.1, (⟨z.2.cache, []⟩ : OCache))) <$> peekS x s =
      peekS x ⟨s.cache, []⟩ := by
  cases h : s.cache (.blake2s x) with
  | some u =>
    rw [peekS_of_some h, peekS_of_some
      (show (⟨s.cache, []⟩ : OCache).cache (.blake2s x) = some u from h), map_pure]
  | none =>
    rw [peekS_of_none h, peekS_of_none
      (show (⟨s.cache, []⟩ : OCache).cache (.blake2s x) = none from h), Functor.map_map]

theorem erase_raw (s : OCache) (t : oSpec.Domain) :
    Prod.map id OwnedCache.cache <$> (ownedRomImpl Bool compSpec t).run s =
      Prod.map id OwnedCache.cache <$> (ownedRomImpl Bool compSpec t).run ⟨s.cache, []⟩ := by
  rw [raw_step, raw_step]

theorem stepO (d : Private) (t : (ooSpec LIdx Node).Domain) (s : OCache × OMarks LIdx) :
    Prod.map id (putO d) <$> (realO (ptO cv) sec t).run s =
      ((actual cv sec ∘ₛ embO) t).run (putO d s) := by
  obtain ⟨a,m⟩ := s
  rcases t with t | i | i
  · simp only [QueryImpl.apply_compose, embO, embed, simulateQ_spec_query, actual, shared,
      StateT.run_mk, putO, realO_run_inl, Functor.map_map]
    have h := congrArg (fun p => (fun z => (z.1, ((⟨z.2, []⟩, d.1), d.2), m) : _ → _ × Both)
      <$> p) (erase_raw a t)
    simp only [Functor.map_map] at h
    exact h
  · simp only [QueryImpl.apply_compose, embO, simulateQ_spec_query, actual, shared,
      StateT.run_mk, putO, realO_run_hid]
    split_ifs
    · rw [← erase_peek]
      simp only [Functor.map_map]; rfl
    · simp only [map_pure]; rfl
  · simp only [QueryImpl.apply_compose, embO, simulateQ_spec_query, actual, shared,
      StateT.run_mk, putO, realO_run_open]
    split_ifs <;> simp only [map_pure] <;> rfl

theorem stepW (m : OMarks LIdx) (t : (owSpec Chain).Domain) (s : WState Chain) :
    Prod.map id (putW m) <$> (realW (wkPt cv) chainSteps t).run s =
      ((actual cv sec ∘ₛ embW) t).run (putW m s) := by
  obtain ⟨⟨a,d⟩,r⟩ := s
  rcases t with t | (⟨i,k⟩ | j | q)
  · simp only [QueryImpl.apply_compose, embW, embed, simulateQ_spec_query, actual, shared,
      StateT.run_mk, putW, realW_run_inl, Functor.map_map]
    have h := congrArg (fun p => (fun z => (z.1, ((⟨z.2, []⟩, d), r), m) : _ → _ × Both)
      <$> p) (erase_raw a t)
    simp only [Functor.map_map] at h
    exact h
  · simp only [QueryImpl.apply_compose, embW, simulateQ_spec_query, actual, shared,
      StateT.run_mk, putW, realW_run_mk]
    split_ifs
    · cases k with
      | zero => simp only [realMk, Functor.map_map]; rfl
      | succ k =>
        simp only [realMk]
        cases h : d (i,k) with
        | none => simp only [map_pure]; rfl
        | some u =>
          dsimp only
          rw [← erase_peek]
          simp only [Functor.map_map]; rfl
    · simp only [map_pure]; rfl
  · simp only [QueryImpl.apply_compose, embW, simulateQ_spec_query, actual, shared,
      StateT.run_mk, putW, realW_run_get]
    split_ifs <;> simp only [map_pure] <;> rfl
  · simp only [QueryImpl.apply_compose, embW, simulateQ_spec_query, actual, shared,
      StateT.run_mk, putW, realW_run_pub, pubW]
    split_ifs
    · rw [← erase_peek]
      simp only [Functor.map_map]; rfl
    · simp only [map_pure]; rfl

variable (S : Node)

theorem runO_phase (x : OracleComp xoSpec α) (s : OCache) (m : OMarks LIdx) (d : Private)
    (hs : s.cache (.blake2s (seedQuery S)) = some cv) :
    (simulateQ (actual cv sec) (O x)).run (putO d (s,m)) =ᵈ
      (fun z => (z.1.1, putO d (z.2,z.1.2))) <$>
        runO ((simulateQ (opReal S sec) x).run m) s := by
  have e := OracleComp.map_run_simulateQ_eq_of_query_map_eq (realO (ptO cv) sec)
    (actual cv sec ∘ₛ embO) (putO d) (stepO cv sec d) (simulateQ wrapO x) (s,m)
  rw [QueryImpl.simulateQ_compose] at e
  rw [O, ← e]
  have h := (real_evalDistEqO S sec cv x s m hs).map (Prod.map id (putO d))
  simp only [Functor.map_map] at h
  exact h

def view (st : Both) := ((st.1.1.1.cache, projC st.1.1.2), st.2)

theorem runW_phase (x : OracleComp xwSpec α) (s : OCache) (m : OMarks LIdx)
    (hs : s.cache (.blake2s (seedQuery S)) = some cv) :
    Prod.map id view <$> (simulateQ (actual cv sec) (W x)).run (putW m (initW s)) =ᵈ
      (fun z => (z.1.1, (z.2.cache, z.1.2.1), m)) <$>
        runO ((simulateQ (wkReal S) x).run (fun _ => none, fun _ => false)) s := by
  have e := OracleComp.map_run_simulateQ_eq_of_query_map_eq (realW (wkPt cv) chainSteps)
    (actual cv sec ∘ₛ embW) (putW m) (stepW cv sec m) (simulateQ wrapW x) (initW s)
  rw [QueryImpl.simulateQ_compose] at e
  rw [W, ← e, Functor.map_map]
  have h := (real_evalDistEqW S cv x s hs).map fun z => (z.1, (z.2.1.cache, z.2.2.1), m)
  simp only [Functor.map_map] at h
  exact h

/- Alternating phases. No restriction on the adaptive programs in any phase. -/
variable {β γ : Type} (first : OracleComp xoSpec α) (second : α → OracleComp xwSpec β)
  (last : α → β → OracleComp xoSpec γ)

noncomputable def phases : OracleComp Program γ := do
  let a ← O first
  let b ← W (second a)
  O (last a b)

abbrev Output (γ : Type) := γ × NCells × OMarks LIdx

noncomputable def phasesX : OracleComp xSpec (Output γ) := do
  let a ← (simulateQ (opReal S sec) first).run (fun _ => none)
  let b ← (simulateQ (wkReal S) (second a.1)).run (fun _ => none, fun _ => false)
  (fun z => (z.1, b.2.1, z.2)) <$> (simulateQ (opReal S sec) (last a.1 b.1)).run a.2

def out (z : γ × Both) : Output γ := (z.1, projC z.2.1.1.2, z.2.2)

theorem last_eq (x : OracleComp xoSpec γ) (s : OCache) (m : OMarks LIdx) (d : Private)
    (hs : s.cache (.blake2s (seedQuery S)) = some cv) :
    out <$> (simulateQ (actual cv sec) (O x)).run (putO d (s,m)) =ᵈ
      (fun z => (z.1.1, projC d.1, z.1.2)) <$> runO ((simulateQ (opReal S sec) x).run m) s := by
  have h := (runO_phase cv sec S x s m d hs).map out
  rw [Functor.map_map] at h
  exact h

abbrev V := (compSpec.QueryCache × NCells) × OMarks LIdx

noncomputable def afterWalk (a : α) (z : β × V) : ProbComp (Output γ) :=
  (fun y => (y.1.1,z.2.1.2,y.1.2)) <$>
    runO ((simulateQ (opReal S sec) (last a z.1)).run z.2.2) ⟨z.2.1.1, []⟩

theorem two_eq (a : α) (s : OCache) (m : OMarks LIdx)
    (hs : s.cache (.blake2s (seedQuery S)) = some cv) :
    out <$> (simulateQ (actual cv sec) (W (second a) >>= fun b => O (last a b))).run
        (putW m (initW s)) =ᵈ
    (runO ((simulateQ (wkReal S) (second a)).run (fun _ => none, fun _ => false)) s >>= fun z =>
      (fun y => (y.1.1, z.1.2.1, y.1.2)) <$>
        runO ((simulateQ (opReal S sec) (last a z.1.1)).run m) z.2) := by
  have h := (runW_phase cv sec S (second a) s m hs).bind_left (afterWalk sec S last a)
  rw [bind_map_left, bind_map_left] at h
  rw [simulateQ_bind, StateT.run_bind, map_bind]
  refine EvalDistEq.trans ?_ (h.trans ?_)
  · refine OracleComp.EvalDistEq.bind_congr_of_support _ fun z hz => ?_
    have e := OracleComp.map_run_simulateQ_eq_of_query_map_eq (realW (wkPt cv) chainSteps)
      (actual cv sec ∘ₛ embW) (putW m) (stepW cv sec m) (simulateQ wrapW (second a)) (initW s)
    rw [QueryImpl.simulateQ_compose] at e
    rw [W, ← e, support_map] at hz
    obtain ⟨u,hu,rfl⟩ := hz
    rw [← QueryImpl.simulateQ_compose] at hu
    have hc := OracleComp.simulateQ_run_preservesInv _ _ (realW_wrapW_hasCv S cv) _ _ hs u hu
    exact last_eq cv sec S (last a u.1) ⟨u.2.1.1.cache,[]⟩ m (u.2.1.2,u.2.2) hc
  · refine OracleComp.EvalDistEq.bind_congr_of_support _ fun z hz => ?_
    have hc := hasCv_of_ownedRomImpl _ hs hz
    -- The final phase ignores the incoming log.
    let d : Private := (∅, fun _ => false)
    have e := (runO_phase cv sec S (last a z.1.1) ⟨z.2.cache,[]⟩ m d hc).symm.trans
      (runO_phase cv sec S (last a z.1.1) z.2 m d hc)
    have e' := e.map fun u => (u.1, z.1.2.1, u.2.2)
    simp only [Functor.map_map] at e'
    exact e'

theorem phases_eq (s : OCache) (hs : s.cache (.blake2s (seedQuery S)) = some cv) :
    out <$> realB cv sec (phases first second last) s =ᵈ
      Prod.fst <$> runO (phasesX sec S first second last) s := by
  have h := (runO_phase cv sec S first s (fun _ => none) (∅,fun _ => false) hs).bind_left
    fun z => out <$> (simulateQ (actual cv sec)
      (W (second z.1) >>= fun b => O (last z.1 b))).run z.2
  rw [bind_map_left] at h
  unfold realB phases phasesX
  rw [simulateQ_bind, StateT.run_bind, map_bind, runO_bind, map_bind]
  refine h.trans (OracleComp.EvalDistEq.bind_congr_of_support _ fun z hz => ?_)
  simp only [runO_bind, runO_map, map_bind, Functor.map_map]
  exact two_eq cv sec S second last z.1.1 z.2 z.1.2 (hasCv_of_ownedRomImpl _ hs hz)

end BonsaiProof.Compression.Joint
