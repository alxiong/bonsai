import BonsaiProof.Compression.JointBudget
import BonsaiProof.Compression.WalkHop

/-!
# The verifier in the joint game

A suffix using only ordinary queries sees the joined cache. In particular, the usual
verification trace witnesses both kinds of hidden input in one run.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Joint

open BonsaiSpec BonsaiSpec.Scheme BonsaiSpec.Concrete.Blake2 BonsaiSpec.Security
  BonsaiSpec.Security.Compression BonsaiProof.Scheme BonsaiProof.StandardModel
  BonsaiProof.StandardModel.Fors BonsaiProof.ROM

abbrev State := WState Chain × OState LIdx

noncomputable def cache (s : State) : compSpec.QueryCache :=
  (joinCache walkSide s.1.1.1 s.2.1.1).cache

noncomputable def raw : QueryImpl oSpec (StateT compSpec.QueryCache ProbComp) :=
  ⟨fun t => StateT.mk fun c => Prod.map id OwnedCache.cache <$>
    (ownedRomImpl Bool compSpec t).run ⟨c, []⟩⟩

theorem raw_step (t : oSpec.Domain) (s : OCache) :
    Prod.map id OwnedCache.cache <$> (ownedRomImpl Bool compSpec t).run s =
      (raw t).run s.cache := by
  rcases t with n | ⟨tag, x⟩
  · simp only [raw, StateT.run_mk, ownedRomImpl_run_inl, Functor.map_map]; rfl
  · cases h : s.cache x with
    | some u =>
      simp only [raw, StateT.run_mk, ownedRomImpl_run_of_some tag h]
      rw [ownedRomImpl_run_of_some tag (show (⟨s.cache, []⟩ : OCache).cache x = some u from h)]
      simp only [map_pure]; rfl
    | none =>
      simp only [raw, StateT.run_mk, ownedRomImpl_run_of_none tag h]
      rw [ownedRomImpl_run_of_none tag (show (⟨s.cache, []⟩ : OCache).cache x = none from h)]
      simp only [Functor.map_map]; rfl

variable (cv : Vector UInt32 8) (sec : LIdx → Node) {α : Type}

noncomputable abbrev ideal := routedIdeal (wkPt cv) chainSteps (ptO cv) sec walkSide

def embed : QueryImpl oSpec (OracleComp Program) :=
  ⟨fun t => liftM (Program.query (.inl t))⟩

theorem ideal_raw_step (t : oSpec.Domain) (s : State) :
    Prod.map id cache <$> ((ideal cv sec ∘ₛ embed) t).run s = (raw t).run (cache s) := by
  let r := (s.1, s.2.1.1, s.2.2.1)
  have h := congrArg (fun p => Prod.map id (fun a : WState Chain × OMarks LIdx =>
      a.1.1.1.cache) <$> (p : ProbComp _))
    (shared_step (wkPt cv) chainSteps (ptO cv) sec walkSide (sideW cv) (sideO cv) (.inl t) r)
  rcases t with n | ⟨tag, x⟩
  · simp only [ideal, routedIdeal, QueryImpl.apply_compose, embed, simulateQ_spec_query,
      route, pair, shared, StateT.run_mk, idealW_run_inl, realW_run_inl, raw,
      Functor.map_map] at h ⊢
    exact h
  · cases hx : walkSide x <;>
      simp only [ideal, routedIdeal, QueryImpl.apply_compose, embed, simulateQ_spec_query,
        route, hx, Bool.false_eq_true, ↓reduceIte, pair, shared, StateT.run_mk, idealW_run_inl,
        realW_run_inl, idealO_run_inl, realO_run_inl, raw, Functor.map_map] at h ⊢ <;>
      exact h

def ordinary (p : OracleComp xSpec α) : OracleComp Program α :=
  simulateQ embed (simulateQ rhoO p)

theorem ordinary_support (p : OracleComp xSpec α) (s : State) {z : α × State}
    (hz : z ∈ support ((simulateQ (ideal cv sec) (ordinary p)).run s)) :
    ∃ b : OCache, (z.1, b) ∈ support (runO p ⟨cache s, []⟩) ∧ b.cache = cache z.2 := by
  have h := OracleComp.map_run_simulateQ_eq_of_query_map_eq (ideal cv sec ∘ₛ embed) raw
    cache (ideal_raw_step cv sec) (simulateQ rhoO p) s
  rw [QueryImpl.simulateQ_compose] at h
  have e := OracleComp.map_run_simulateQ_eq_of_query_map_eq (ownedRomImpl Bool compSpec)
    raw OwnedCache.cache raw_step (simulateQ rhoO p) ⟨cache s, []⟩
  have hm : (z.1, cache z.2) ∈ support (Prod.map id cache <$>
      (simulateQ (ideal cv sec) (ordinary p)).run s) := by
    rw [support_map]
    exact ⟨z, hz, rfl⟩
  unfold ordinary at hm
  rw [h, ← show Prod.map id OwnedCache.cache <$> runO p ⟨cache s, []⟩ =
    (simulateQ raw (simulateQ rhoO p)).run (cache s) from e, support_map] at hm
  obtain ⟨⟨a, b⟩, hy, he⟩ := hm
  obtain ⟨ha, hb⟩ := Prod.mk.inj he
  exact ⟨b, ha ▸ hy, hb⟩


variable (S : Node)

theorem seed_preserved :
    QueryImpl.PreservesInv (pair (idealW (wkPt cv) chainSteps) (idealO (ptO cv) sec))
      (fun st : State => st.1.1.1.cache (.blake2s (seedQuery S)) = some cv) := by
  intro t st h z hz
  rcases t with t | t <;> simp only [pair, StateT.run_mk, support_map] at hz <;>
    obtain ⟨y, hy, rfl⟩ := hz
  · rcases t with t | a | a | q
    · rw [idealW_run_inl, support_map] at hy
      obtain ⟨u, hu, rfl⟩ := hy
      apply hasCv_of_ownedRomImpl (liftM (oSpec.query t)) h
      rw [simulateQ_spec_query]
      exact hu
    · rw [idealW_run_mk] at hy
      split_ifs at hy
      · rw [support_map] at hy
        obtain ⟨u, -, rfl⟩ := hy
        exact h
      · rw [support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact h
    · rw [idealW_run_get] at hy
      split_ifs at hy
      · rw [support_map] at hy
        obtain ⟨u, -, rfl⟩ := hy
        exact h
      · rw [support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact h
    · rw [idealW_run_pub, pubW] at hy
      split_ifs at hy
      · rw [support_map] at hy
        obtain ⟨u, hu, rfl⟩ := hy
        exact hasCv_of_peekS h hu
      · rw [support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact h
  · exact h

theorem seed_cache {p : OracleComp Program α} {s : OCache}
    (hcv : s.cache (.blake2s (seedQuery S)) = some cv) {z : α × State}
    (hz : z ∈ support (idealB cv sec p s)) : cache z.2 (.blake2s (seedQuery S)) = some cv := by
  have hside : walkSide (.blake2s (seedQuery S)) = true := by
    simp [walkSide, fShape_of_not_final (x := seedQuery S) rfl]
  unfold cache
  simp only [join_get, hside, ↓reduceIte]
  exact OracleComp.simulateQ_run_preservesInv _ _ (seed_preserved cv sec S)
    _ _ hcv z hz

/-- The verifier queried a hidden WOTS step or the secret of a challenged, unopened leaf. -/
def Win (tr : Array Scheme.Query) (cells : (cellSpec Chain).QueryCache) (marks : OMarks LIdx) :
    Prop :=
  WinC S tr (projC cells) ∨
    ∃ j, marks j = some false ∧ lookupF tr S (leafAddrs.get j) (sec j) ≠ none

theorem bad_of_win (st : State) (tr : Array Scheme.Query) (b : OCache)
    (hb : b.cache = cache st) (hs : cache st (.blake2s (seedQuery S)) = some cv)
    (ht : ∀ e ∈ tr, HoldsF b e)
    (hw : Win sec S tr st.1.1.2 st.2.2.1) :
    BadW (wkPt cv) chainSteps st.1 ∨ BadO (ptO cv) sec st.2 := by
  have hF (A : Address) (x : Node) (h : lookupF tr S A x ≠ none) :
      cache st (.blake2s ⟨cv, fBlock A x, counter 106, true⟩) ≠ none := by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp h
    obtain ⟨cv', u, h₁, h₂, -⟩ := ht _ (mem_of_lookup hy) S A x y rfl
    rw [hb, hs] at h₁
    obtain rfl := Option.some.inj h₁
    rw [← hb]
    exact Option.ne_none_iff_exists'.mpr ⟨u, h₂⟩
  rcases hw with ⟨a, x, hlt, hx, hnx, hl⟩ | ⟨j, hj, hl⟩
  · left
    cases hr : st.1.1.2 a with
    | none => simp [projC, hr] at hx
    | some r =>
      simp only [projC, hr, Option.map_some, Option.some.injEq] at hx
      subst x
      refine ⟨a, r, hlt, hr, fun h => hnx (by simp [projC, h]), ?_⟩
      have he : cache st (.blake2s (wkPt cv a.1 a.2 r)) ≠ none :=
        hF (a.1.1.chainStep a.1.2 a.2) (first20s r) hl
      simpa only [cache, join_get, sideW, ↓reduceIte] using he
  · refine .inr (.inr ⟨j, hj, ?_⟩)
    have he : cache st (.blake2s (ptO cv j (sec j))) ≠ none := hF (leafAddrs.get j) (sec j) hl
    simpa only [cache, join_get, sideO, Bool.false_eq_true, ↓reduceIte] using he


/-- Keep the whole prefix output. Verification uses the root, message and signature
selected by the prefix. -/
noncomputable def finish (p : OracleComp Program α) (root : α → Node) (msg sig : α → Bytes) :
    OracleComp Program (α × Bool × Array Scheme.Query) := do
  let a ← p
  let v ← ordinary ((verifyMsg hashesC.logging (PublicKey.encode ⟨S, root a⟩)
    (msg a) (sig a)).run #[])
  pure (a, v)

/-- An adaptive prefix using walks, challenges and openings, followed by Bonsai verification.
The budget covers the prefix and the verifier together. -/
theorem verification_le (p : OracleComp Program α) (root : α → Node) (msg sig : α → Bytes)
    {q : ℕ} (hp : IsQueryBoundP (finish S p root msg sig)
      (charged (udShape chainK) fShape · = true) q)
    (s : OCache) (hs : s.Covered) (hcv : s.cache (.blake2s (seedQuery S)) = some cv)
    (hw0 : (s.log.countP fun e => udShape chainK e.2) = 0)
    (ho0 : (s.log.countP fun e => fShape e.2) = 0) :
    Pr{let secrets ← ($ᵗ (LIdx → Node) : ProbComp _); let z ← realB cv secrets (finish S p root msg sig) s}[
        Win secrets S z.1.2.2 z.2.1.1.2 z.2.2] ≤ 1 / 2 ^ 160 * q := by
  refine bonsai_le cv _ hp s hs hw0 ho0 (fun secrets a => Win secrets S a.2.2) ?_
  intro secrets z hz hw
  have hseed := seed_cache cv secrets S hcv hz
  unfold idealB idealRun at hz
  rw [← QueryImpl.simulateQ_compose] at hz
  unfold finish at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨a, -, v, hv, rfl⟩ := hz
  obtain ⟨b, hb, he⟩ := ordinary_support cv secrets _ _ hv
  exact bad_of_win cv secrets S v.2 v.1.2 b he hseed
    (entries_of_logging (P := HoldsF)
      (fun _ _ _ h hle S A X y hq => (h S A X y hq).mono hle) holdsF_query
      (g := fun _ _ H => verifyMsg H (PublicKey.encode ⟨S, root a.1⟩) (msg a.1) (sig a.1))
      ⟨fun F H => map_verifyMsg F H _ _ _⟩ _ hb) hw


/-! ## From the adversary's budget -/

open BonsaiSpec.Security.Notions BonsaiProof.Generic BonsaiProof.StandardModel.Collection

noncomputable def budget : Budget (OracleComp Program) where
  B n x := IsQueryBoundP x (charged (udShape chainK) fShape · = true) n
  pure' _ := isQueryBoundP_pure _ _ _
  bind' h hf := isQueryBoundP_bind h fun a _ => hf a
  mono hnk h := h.mono hnk

theorem budget_unif (t : ℕ) : budget.B 0 (ordinary (unifX t)) := by
  simp only [ordinary, unifX, simulateQ_spec_query, rhoO, embed]
  simp only [budget]
  exact (isQueryBoundP_query_iff _ _ _).2 fun h => by cases h

theorem budget_comp (x : Security.Compression.Query) : budget.B 1 (ordinary (compX x)) := by
  simp only [ordinary, compX, simulateQ_spec_query, rhoO, embed]
  simp only [budget]
  exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos

abbrev Signer (α : Type) :=
  α → Bytes → StateT prfSpec.QueryCache (OracleComp Program) (Option Bytes)

variable (setup : OracleComp Program α) (root : α → Node) (sgn : Signer α)
    (A : Security.Compression.Adversary)

/-- The setup can retain signer data as well as the public root. -/
noncomputable def attack := do
  let a ← setup
  let z ← (forgeRunC ⟨fun t => StateT.lift (ordinary (unifX t))⟩ ⟨fun x => StateT.lift (ordinary (compX x))⟩
    (sgn a) (PublicKey.encode ⟨S, root a⟩) A).run ∅
  pure (a, z)

noncomputable def experiment :=
  finish S (attack S setup root sgn A) (fun a => root a.1)
    (fun a => a.2.1.1.1) (fun a => a.2.1.1.2)

variable (hsetup : budget.B 0 setup)
    (hsgn : ∀ a M s, budget.B 0 ((sgn a M).run s))
    {q qs : ℕ} (hA : A.QueryBound q qs)

-- The nested program and signer state make the monad lift expensive to synthesize.
set_option synthInstance.maxHeartbeats 80000 in
include hsetup hsgn hA in
theorem experiment_budget : budget.B q (experiment S setup root sgn A) := by
  unfold experiment finish attack
  rw [bind_assoc]
  refine budget.zero_bind hsetup fun a => ?_
  rw [bind_assoc]
  simp only [pure_bind]
  let b := budget.stateT prfSpec.QueryCache
  let Ψ : OracleComp xSpec →ᵐ StateT prfSpec.QueryCache (OracleComp Program) :=
    (MonadHom.ofLift (OracleComp Program) (StateT prfSpec.QueryCache (OracleComp Program))).comp
      ((simulateQ' embed).comp (simulateQ' rhoO))
  have hC : (@Hashes.compression (StateT prfSpec.QueryCache (OracleComp Program)) _
      ⟨fun x => (StateT.lift (ordinary (compX x)) : StateT prfSpec.QueryCache (OracleComp Program) _)⟩) =
      hashesC.map Ψ :=
    (compression_map _ ⟨fun x => compX x⟩ _ fun _ => rfl).symm
  have h := b.forgeVerify ⟨fun t => StateT.lift (ordinary (unifX t))⟩
    ⟨fun x => StateT.lift (ordinary (compX x))⟩
    (sgn a) (fun t => budget.stateT_liftM (budget_unif t))
    (fun x => budget.stateT_liftM (budget_comp x)) (fun M => hsgn a M)
    (hA.comp (PublicKey.encode ⟨S, root a⟩)) (fun z v => (z, v)) ∅
  rw [hC] at h
  simp only [← map_verifyMsg, StateT.run_bind, StateT.run_map] at h
  change IsQueryBoundP _ _ q at h ⊢
  rw [← isQueryBoundP_map_iff _ (fun _ => ()) _, map_bind] at h ⊢
  refine IsQueryBoundP.bind_mono_right h fun z _ k hk => ?_
  rw [isQueryBoundP_map_iff, isQueryBoundP_map_iff] at hk
  change IsQueryBoundP ((liftM (ordinary (verifyMsg hashesC
    (PublicKey.encode ⟨S, root a⟩) z.1.1.1 z.1.1.2)) :
      StateT prfSpec.QueryCache (OracleComp Program) Bool).run z.2) _ k at hk
  rw [StateT.run_liftM, bind_pure_comp, isQueryBoundP_map_iff, ← Natural.fst_run_logging
    (g := fun _ _ H => verifyMsg H (PublicKey.encode ⟨S, root a⟩) z.1.1.1 z.1.1.2)
    ⟨fun F H => map_verifyMsg F H _ _ _⟩ hashesC #[]] at hk
  rw [isQueryBoundP_map_iff, bind_pure_comp, isQueryBoundP_map_iff]
  unfold ordinary at hk
  rw [simulateQ_map, simulateQ_map, isQueryBoundP_map_iff] at hk
  exact hk

include hsetup hsgn hA in
/-- The joint hidden-input bound for an arbitrary adversary against any setup and signer
that use no raw compression queries of either charged class. -/
theorem experiment_le (s : OCache) (hs : s.Covered)
    (hcv : s.cache (.blake2s (seedQuery S)) = some cv)
    (hw0 : (s.log.countP fun e => udShape chainK e.2) = 0)
    (ho0 : (s.log.countP fun e => fShape e.2) = 0) :
    Pr{let secrets ← ($ᵗ (LIdx → Node) : ProbComp _); let z ← realB cv secrets (experiment S setup root sgn A) s}[
        Win secrets S z.1.2.2 z.2.1.1.2 z.2.2] ≤ 1 / 2 ^ 160 * q :=
  verification_le cv S _ _ _ _ (experiment_budget S setup root sgn A hsetup hsgn hA)
    s hs hcv hw0 ho0

end BonsaiProof.Compression.Joint
