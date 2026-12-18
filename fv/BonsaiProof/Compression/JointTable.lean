import BonsaiProof.Compression.HiddenJoint

/-!
# Routing two private interfaces to one real compression table

`shared` uses a single cache for raw compression queries, walks and openings. It discards
the owner log, which the real handlers never read. `route` sends a raw compression query to
the component owning its input, including arbitrary queries outside the scheme. For any
partition separating the private points, `run_shared` recovers the exact single-table run
from the product, including the final cache, cells, and marks.
-/

open OracleSpec OracleComp

namespace BonsaiProof.Compression.Joint

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Security.Compression BonsaiProof.ROM

abbrev Side := Security.Compression.Query → Bool

/-- True selects the walks. -/
def joinCache (side : Side) (a b : OCache) : OCache :=
  ⟨QueryCache.ofFn fun x => if side x then a.cache x else b.cache x, []⟩

theorem join_get (side : Side) (a b : OCache) (x : Security.Compression.Query) :
    (joinCache side a b).cache x = if side x then a.cache x else b.cache x := rfl

theorem join_self (side : Side) (a : OCache) : joinCache side a a = ⟨a.cache, []⟩ := by
  unfold joinCache
  congr 1
  ext x : 1
  show (if side x then a.cache x else a.cache x) = a.cache x
  simp

theorem join_update (side : Side) (a b : OCache) (x : Security.Compression.Query)
    (u : compSpec.Range x) (l : List (Bool × Security.Compression.Query)) :
    (if side x then joinCache side ⟨a.cache.cacheQuery x u, l⟩ b
      else joinCache side a ⟨b.cache.cacheQuery x u, l⟩) =
    (⟨(joinCache side a b).cache.cacheQuery x u, []⟩ : OCache) := by
  cases hx : side x <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    refine congrArg (fun c => (⟨c, []⟩ : OCache)) ?_ <;> ext y : 1
  all_goals
    dsimp only [QueryCache.ofFn]
    by_cases e : y = x
    · subst y
      simp [hx]
    · simp [QueryCache.cacheQuery_of_ne _ _ e, join_get]

theorem peek_left (side : Side) (a b : OCache) {x : Input UInt32}
    (hx : side (.blake2s x) = true) :
    (fun z => (z.1, joinCache side z.2 b)) <$> peekS x a = peekS x (joinCache side a b) := by
  have e : (joinCache side a b).cache (.blake2s x) = a.cache (.blake2s x) := by
    simp [join_get, hx]
  cases h : a.cache (.blake2s x) with
  | some u => rw [peekS_of_some h, peekS_of_some (e.trans h), map_pure]
  | none =>
    rw [peekS_of_none h, peekS_of_none (e.trans h), Functor.map_map]
    refine congrArg (· <$> ($ᵗ Vector UInt32 8 : ProbComp _)) (funext fun u => ?_)
    exact Prod.ext rfl (by simpa only [joinCache, hx, ↓reduceIte] using join_update side a b (.blake2s x) u a.log)

theorem peek_right (side : Side) (a b : OCache) {x : Input UInt32}
    (hx : side (.blake2s x) = false) :
    (fun z => (z.1, joinCache side a z.2)) <$> peekS x b = peekS x (joinCache side a b) := by
  have e : (joinCache side a b).cache (.blake2s x) = b.cache (.blake2s x) := by
    simp [join_get, hx]
  cases h : b.cache (.blake2s x) with
  | some u => rw [peekS_of_some h, peekS_of_some (e.trans h), map_pure]
  | none =>
    rw [peekS_of_none h, peekS_of_none (e.trans h), Functor.map_map]
    refine congrArg (· <$> ($ᵗ Vector UInt32 8 : ProbComp _)) (funext fun u => ?_)
    exact Prod.ext rfl (by simpa only [joinCache, hx, Bool.false_eq_true, ↓reduceIte] using join_update side a b (.blake2s x) u b.log)

abbrev sharedSpec (I J Sct : Type) :=
  oSpec + (walkSpec I + (hidSpec J + openSpec J Sct))

variable {I J Sct α : Type}

/-- A caller sees one raw oracle. All ordinary queries at a point go to the same table. -/
def route (side : Side) : QueryImpl (sharedSpec I J Sct) (OracleComp (spec I J Sct)) :=
  ⟨fun t => match t with
    | .inl (.inl k) => liftM ((spec I J Sct).query (.inl (.inl (.inl k))))
    | .inl (.inr (tag, x)) =>
      if side x then liftM ((spec I J Sct).query (.inl (.inl (.inr (tag, x)))))
      else liftM ((spec I J Sct).query (.inr (.inl (.inr (tag, x)))))
    | .inr (.inl i) => liftM ((spec I J Sct).query (.inl (.inr i)))
    | .inr (.inr i) => liftM ((spec I J Sct).query (.inr (.inr i)))⟩

def combine (side : Side) (s : WState I × OCache × OMarks J) : WState I × OMarks J :=
  (((joinCache side s.1.1.1 s.2.1, s.1.1.2), s.1.2), s.2.2)

variable [DecidableEq I] [DecidableEq J]
  (w : I → ℕ → Vector UInt32 8 → Input UInt32) (n : ℕ)
  (o : J → Sct → Input UInt32) (sec : J → Sct)

noncomputable def shared : QueryImpl (sharedSpec I J Sct) (StateT (WState I × OMarks J) ProbComp) :=
  ⟨fun t => match t with
    | .inl t => StateT.mk fun s =>
        (fun z => (z.1, ((⟨z.2.cache, []⟩, s.1.1.2), s.1.2), s.2)) <$>
          (ownedRomImpl Bool compSpec t).run s.1.1.1
    | .inr (.inl i) => StateT.mk fun s =>
        (fun z => (z.1, z.2, s.2)) <$> (realW w n (.inr i)).run s.1
    | .inr (.inr i) => StateT.mk fun s =>
        (fun z => (z.1, ((z.2.1, s.1.1.2), s.1.2), z.2.2)) <$>
          (realO o sec (.inr i)).run (s.1.1.1, s.2)⟩

variable (side : Side)
  (hw : ∀ i k u, side (.blake2s (w i k u)) = true)
  (ho : ∀ j s, side (.blake2s (o j s)) = false)

include hw ho in
theorem shared_step (t : (sharedSpec I J Sct).Domain) (s : WState I × OCache × OMarks J) :
    Prod.map id (combine side) <$>
        ((pair (realW w n) (realO o sec) ∘ₛ route side) t).run s =
      (shared w n o sec t).run (combine side s) := by
  obtain ⟨⟨⟨a, d⟩, r⟩, b, m⟩ := s
  rcases t with (k | ⟨tag, x⟩) | ((⟨i, k⟩ | j | q) | j | j)
  · simp only [QueryImpl.apply_compose, route, simulateQ_spec_query, pair, shared,
      StateT.run_mk, realW_run_inl, ownedRomImpl_run_inl, Functor.map_map]
    rfl
  · cases hx : side x <;>
      simp only [QueryImpl.apply_compose, route, hx, Bool.false_eq_true, ↓reduceIte,
        simulateQ_spec_query, pair, shared, StateT.run_mk, realW_run_inl, realO_run_inl,
        Functor.map_map, combine]
    · have e : (joinCache side a b).cache x = b.cache x := by simp [join_get, hx]
      cases h : b.cache x with
      | some u =>
        rw [ownedRomImpl_run_of_some tag h, ownedRomImpl_run_of_some tag (e.trans h)]
        simp only [map_pure]; rfl
      | none =>
        rw [ownedRomImpl_run_of_none tag h, ownedRomImpl_run_of_none tag (e.trans h),
          Functor.map_map, Functor.map_map]
        refine congrArg (· <$> ($ᵗ compSpec.Range x : ProbComp _)) (funext fun u => ?_)
        have he := join_update side a b x u ((tag, x) :: b.log)
        simp only [hx, Bool.false_eq_true, ↓reduceIte] at he
        simp only [Prod.map, combine, OwnedCache.record, he, id_eq]
    · have e : (joinCache side a b).cache x = a.cache x := by simp [join_get, hx]
      cases h : a.cache x with
      | some u =>
        rw [ownedRomImpl_run_of_some tag h, ownedRomImpl_run_of_some tag (e.trans h)]
        simp only [map_pure]; rfl
      | none =>
        rw [ownedRomImpl_run_of_none tag h, ownedRomImpl_run_of_none tag (e.trans h),
          Functor.map_map, Functor.map_map]
        refine congrArg (· <$> ($ᵗ compSpec.Range x : ProbComp _)) (funext fun u => ?_)
        have he := join_update side a b x u ((tag, x) :: a.log)
        simp only [hx, ↓reduceIte] at he
        simp only [Prod.map, combine, OwnedCache.record, he, id_eq]
  · simp only [QueryImpl.apply_compose, route, simulateQ_spec_query, pair, shared,
      StateT.run_mk, realW_run_mk, combine, Functor.map_map]
    split_ifs
    · cases k with
      | zero => simp only [realMk, Functor.map_map]; rfl
      | succ k =>
        simp only [realMk]
        cases h : d (i, k) with
        | none => simp only [map_pure]; rfl
        | some u =>
          dsimp only
          rw [← peek_left side a b (hw i k u)]
          simp only [Functor.map_map]; rfl
    · simp only [map_pure]; rfl
  · simp only [QueryImpl.apply_compose, route, simulateQ_spec_query, pair, shared,
      StateT.run_mk, realW_run_get, combine]
    split_ifs <;> simp only [map_pure] <;> rfl
  · simp only [QueryImpl.apply_compose, route, simulateQ_spec_query, pair, shared,
      StateT.run_mk, realW_run_pub, combine, pubW]
    split_ifs
    · rw [← peek_left side a b (hw _ _ _)]
      simp only [Functor.map_map]; rfl
    · simp only [map_pure]; rfl
  · simp only [QueryImpl.apply_compose, route, simulateQ_spec_query, pair, shared,
      StateT.run_mk, realO_run_hid, combine]
    split_ifs
    · rw [← peek_right side a b (ho _ _)]
      simp only [Functor.map_map]; rfl
    · simp only [map_pure]; rfl
  · simp only [QueryImpl.apply_compose, route, simulateQ_spec_query, pair, shared,
      StateT.run_mk, realO_run_open, combine]
    split_ifs <;> simp only [map_pure] <;> rfl

include hw ho in
theorem run_shared (p : OracleComp (sharedSpec I J Sct) α) (s : OCache) :
    Prod.map id (combine side) <$>
        realRun w n o sec (simulateQ (route side) p) s s =
      (simulateQ (shared w n o sec) p).run (initW ⟨s.cache, []⟩, fun _ => none) := by
  have h := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (pair (realW w n) (realO o sec) ∘ₛ route side) (shared w n o sec) (combine side)
    (shared_step w n o sec side hw ho) p (initW s, s, fun _ => none)
  rw [QueryImpl.simulateQ_compose] at h
  simpa only [combine, join_self, initW] using h

end BonsaiProof.Compression.Joint
