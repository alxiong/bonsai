import ROM.B6CInv
import ROM.B6CUniform

/-!
# B6-C: the domination at uniform sampling and at BLAKE2s

Three cases of the domination of the compression experiment by the eager game (`DomE`,
`ROM/B6CInv.lean`): from a state of the invariant without the bad event, a step of the eager game
at uniform sampling, at an honest BLAKE2s hash or at a BLAKE2s compression of the adversary, read
through `viewE` and restricted to a final table without the bad event, puts on every event at most
the mass of the step of the compression experiment from the table that `viewE` reads.

Plan: `fv/plans/stretch-b6.md` (in Lean: the proof of the simulation bound).

- `domE_unif`: uniform sampling. Both steps sample the same value and keep their states.
- `domE_honS`: an honest BLAKE2s hash. For a message that is not a call of F, H or G of the key,
  every final table has the bad event. Otherwise the first compression of the composed hash reads
  a presampled value, and the final compression reads the BLAKE2s answer and the own answer of the
  table, which are both present or both absent (`InvE.pair`). If they are absent, the eager game
  samples both and the compression experiment samples one chaining value, and the two steps are
  equal in distribution through `completeS_evalDistEq`.
- `domE_advS`: a BLAKE2s compression of the adversary. `viewR` at a BLAKE2s compression is the
  answer of `stepS` read on the table, so both steps read the same entries or sample one fresh
  answer; a rerouted compression samples the BLAKE2s answer and the own answer, coupled by
  `completeS_evalDistEq`. The table of the compression experiment changes only at the query.

In all three cases the step of the eager game, read through `viewE`, is equal in distribution to
the step of the compression experiment, or has the bad event on every final table.
-/

open OracleSpec OracleComp ENNReal

namespace ROM.B6C

open Surface Surface.Spec Surface.Blake2 Surface.Compression

namespace DomS

/-- A step whose mapped distribution equals the step of the compression experiment dominates. -/
theorem dom_of_evalDistEq {S : Node} {t : xSpec.Domain} {s : GState}
    (h : (fun z => (z.1, viewE z.2)) <$> (sem progE t).run s =ᵈ (implR t).run (viewE s))
    (Q : xSpec.Range t × compSpec.QueryCache → Prop) :
    Pr{let z ← (sem progE t).run s}[Q (z.1, viewE z.2) ∧ ¬ BadE S z.2] ≤
      Pr{let z ← (implR t).run (viewE s)}[Q z] := by
  refine (prEvent_and_le_left _ _ _).trans (le_of_eq ?_)
  rw [← h.prEvent_eq, prEvent_map]

/-- The compression experiment at uniform sampling samples and keeps its table. -/
theorem implR_inl_run (n : ℕ) (c : compSpec.QueryCache) : (implR (.inl n)).run c =
    (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)) >>= fun u => pure (u, c) := by
  simp [implR, rhoR, unifFwdImpl, QueryImpl.liftTarget_apply]

/-- The compression experiment at a compression of the adversary is one query to the lazily sampled
compression function. -/
theorem implR_comp_run (q : Compression.Query) (c : compSpec.QueryCache) :
    (implR (.inr (.inr q))).run c = (compSpec.randomOracle q).run c := by
  simp [implR, rhoR]

/-- The program of a BLAKE2s compression of the simulator over the table, for the presampled
values `pre`. -/
def progS (pre : List (Vector UInt32 16 × Vector UInt32 8)) (x : Input UInt32) :
    OracleComp tapeSpec (Vector UInt32 8) :=
  if x.h = initState 0 32 ∧ x.t = counter 64 ∧ x.f = false then
    match pre.lookup x.m with
    | some v => pure v
    | none => tOwnS x
  else if x.f = true then
    match pre.find? (fun e => decide (e.2 = x.h)) with
    | some (b, _) =>
      match decodeFinal 0 [b] x.m x.t with
      | some (_, msg) => do
        let r ← tFinS msg
        let v ← tOwnS x
        pure (completeS r v)
      | none => tOwnS x
    | none => tOwnS x
  else tOwnS x

/-- `stepS` reads the presampled values and keeps the core of the simulator. -/
theorem stepS_run (x : Input UInt32) (core : SimCore) :
    (stepS x).run core = (fun v => (v, core)) <$> progS core.pre x := by
  simp only [stepS, progS, StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs <;> (repeat' split) <;> simp_all

/-! ## Lists of presampled values -/

/-- A value that `lookup` finds is in the list. -/
theorem mem_of_lookup {l : List (Vector UInt32 16 × Vector UInt32 8)} {a : Vector UInt32 16}
    {v : Vector UInt32 8} (h : l.lookup a = some v) : (a, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons e l ih =>
    obtain ⟨k, w⟩ := e
    by_cases hk : a = k
    · subst hk
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hk] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- In a list with distinct keys, `lookup` finds the value of every entry. -/
theorem lookup_of_mem {l : List (Vector UInt32 16 × Vector UInt32 8)} {a : Vector UInt32 16}
    {v : Vector UInt32 8} (hn : (l.map Prod.fst).Nodup) (h : (a, v) ∈ l) :
    l.lookup a = some v := by
  induction l with
  | nil => simp at h
  | cons e l ih =>
    obtain ⟨k, w⟩ := e
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.1 h with h | h
    · cases h
      simp
    · have hk : a ≠ k := fun e => hn.1 ⟨(a, v), h, e⟩
      simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hk]
      exact ih hn.2 h

/-- In a list with distinct values, the search for a value finds its entry. -/
theorem find?_of_mem {l : List (Vector UInt32 16 × Vector UInt32 8)} {a : Vector UInt32 16}
    {v : Vector UInt32 8} (hn : (l.map Prod.snd).Nodup) (h : (a, v) ∈ l) :
    l.find? (fun e => decide (e.2 = v)) = some (a, v) := by
  induction l with
  | nil => simp at h
  | cons e l ih =>
    obtain ⟨k, w⟩ := e
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.1 h with h | h
    · cases h
      simp
    · have hw : w ≠ v := fun e => hn.1 ⟨(a, v), h, e.symm⟩
      simp only [List.find?_cons, hw, decide_false]
      exact ih hn.2 h

/-! ## The compression table of a table -/

/-- `Classical.choose` of two equal predicates is the same. -/
theorem choose_congr {α : Type} {p q : α → Prop} (e : p = q) (hp : ∃ a, p a)
    (hq : ∃ a, q a) : Classical.choose hp = Classical.choose hq := by
  subst e
  rfl

/-- `viewR` at a BLAKE2b compression reads only chaining values, BLAKE2b answers and the own
answer at the compression. -/
theorem viewR_congr_b (pre : List (Vector UInt32 16 × Vector UInt32 8))
    {c c' : tapeSpec.QueryCache} (y : Input UInt64)
    (hmid : ∀ ch, c' (midPt ch) = c (midPt ch))
    (hfin : ∀ p, (∀ m, p ≠ .blake2s m) → c' (.inl p) = c (.inl p))
    (hown : c' (ownPt (.blake2b y)) = c (ownPt (.blake2b y))) :
    viewR pre c' (.blake2b y) = viewR pre c (.blake2b y) := by
  have hI : IsCV c' = IsCV c := by
    funext ch v
    simp only [IsCV, hmid]
  simp only [viewR, QueryCache.ofFn_apply]
  by_cases h : ∃ ch, IsCV c ch y.h
  · have h' : ∃ ch, IsCV c' ch y.h := hI ▸ h
    rw [dite_eq_left h, dite_eq_left h', choose_congr (by rw [hI]) h' h]
    generalize Classical.choose h = ch
    split
    · split
      · next p hp =>
        obtain ⟨km, -, hkm⟩ := Option.bind_eq_some_iff.1 hp
        rw [hfin p (pointB_eq_some hkm).2.1]
      · exact hown
    · exact ite_congr rfl (fun _ => hmid _) (fun _ => hown)
  · have h' : ¬ ∃ ch, IsCV c' ch y.h := hI ▸ h
    rw [dite_eq_right h, dite_eq_right h']
    exact hown

/-- `viewR` at a BLAKE2s compression reads only the own answer at the compression and the
BLAKE2s answer at the message that it completes. -/
theorem viewR_congr_s (pre : List (Vector UInt32 16 × Vector UInt32 8))
    {c c' : tapeSpec.QueryCache} (y : Input UInt32)
    (hown : c' (ownPt (.blake2s y)) = c (ownPt (.blake2s y)))
    (hfin : ∀ b hb k msg, y.f = true → pre.find? (fun e => decide (e.2 = y.h)) = some (b, hb) →
      decodeFinal 0 [b] y.m y.t = some (k, msg) →
        c' (.inl (.blake2s msg)) = c (.inl (.blake2s msg))) :
    viewR pre c' (.blake2s y) = viewR pre c (.blake2s y) := by
  simp only [viewR, QueryCache.ofFn_apply]
  split_ifs with h1 h2
  · split
    · rfl
    · exact hown
  · split
    · next b hb hfi =>
      split
      · next k msg hd => rw [hown, hfin b hb k msg h2 hfi hd]
      · exact hown
    · exact hown
  · exact hown

/-- A table with one more own answer at a BLAKE2s compression whose `viewR` is that own answer
stands for the compression table with one more entry. -/
theorem viewR_own (pre : List (Vector UInt32 16 × Vector UInt32 8)) (c : tapeSpec.QueryCache)
    (x : Input UInt32) (u : Vector UInt32 8)
    (hv : ∀ c : tapeSpec.QueryCache, viewR pre c (.blake2s x) = c (ownPt (.blake2s x))) :
    viewR pre (c.cacheQuery (ownPt (.blake2s x)) u) =
      (viewR pre c).cacheQuery (.blake2s x) u := by
  ext q : 1
  rcases q with y | y
  · by_cases hy : y = x
    · subst hy
      rw [hv, QueryCache.cacheQuery_self c (ownPt (.blake2s y)) u,
        QueryCache.cacheQuery_self (viewR pre c) (.blake2s y) u]
    · rw [QueryCache.cacheQuery_of_ne (viewR pre c) (t := .blake2s x) u (by simpa using hy)]
      refine viewR_congr_s pre y
        (QueryCache.cacheQuery_of_ne c (t := ownPt (.blake2s x)) u (by simpa using hy)) ?_
      intros
      exact QueryCache.cacheQuery_of_ne c (t := ownPt (.blake2s x)) u (by simp)
  · rw [QueryCache.cacheQuery_of_ne (viewR pre c) (t := .blake2s x) u (by simp)]
    exact viewR_congr_b pre y
      (fun _ => QueryCache.cacheQuery_of_ne c (t := ownPt (.blake2s x)) u (by simp))
      (fun _ _ => QueryCache.cacheQuery_of_ne c (t := ownPt (.blake2s x)) u (by simp))
      (QueryCache.cacheQuery_of_ne c (t := ownPt (.blake2s x)) u (by simp))

/-- A table with the BLAKE2s answer at a message completed after a presampled block and the own
answer at its final compression stands for the compression table with the completed answer at
that compression. -/
theorem viewR_pair {pre : List (Vector UInt32 16 × Vector UInt32 8)} {c c' : tapeSpec.QueryCache}
    {x : Input UInt32} {msg : Bytes} {b : Vector UInt32 16} {r : Node} {v : Vector UInt32 8}
    (hk : (pre.map Prod.fst).Nodup) (hn : (pre.map Prod.snd).Nodup)
    (hbl : (blocks #[] msg : List (Vector UInt32 16)) = [b, x.m]) (hct : x.t = counter msg.size)
    (hf : x.f = true) (hl : pre.lookup b = some x.h)
    (hr : c' (.inl (.blake2s msg)) = some r) (hvv : c' (ownPt (.blake2s x)) = some v)
    (hrest : ∀ e, e ≠ .inl (.blake2s msg) → e ≠ ownPt (.blake2s x) → c' e = c e) :
    viewR pre c' = (viewR pre c).cacheQuery (.blake2s x) (completeS r v) := by
  have hdec : decodeFinal 0 [b] x.m x.t = some (#[], msg) := by
    have := decodeFinal_complete bb_lt_s (key := #[]) (msg := msg) (by simp)
      (P := [b]) (m := x.m) hbl
    simpa [hct] using this
  ext q : 1
  rcases q with y | y
  · by_cases hy : y = x
    · subst hy
      rw [QueryCache.cacheQuery_self (viewR pre c) (.blake2s y) (completeS r v)]
      simp only [viewR, QueryCache.ofFn_apply]
      have hfi := find?_of_mem hn (mem_of_lookup hl)
      simp [hf, hfi, hdec, hr, hvv]
      rfl
    · rw [QueryCache.cacheQuery_of_ne (viewR pre c) (t := .blake2s x) (completeS r v)
        (by simpa using hy)]
      refine viewR_congr_s pre y (hrest _ (by simp) (by simpa using hy)) ?_
      intro b' hb' k msg' hf' hfi hd
      refine hrest _ ?_ (by simp)
      intro he
      simp only [Sum.inl.injEq, Point.blake2s.injEq] at he
      subst he
      obtain ⟨hks, hbl', hct'⟩ := decodeFinal_sound hd
      obtain rfl : k = #[] := Array.eq_empty_of_size_eq_zero hks
      rw [hbl] at hbl'
      simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at hbl'
      obtain ⟨rfl, hm⟩ := hbl'
      have hmem := List.mem_of_find?_eq_some hfi
      have hh := List.find?_some hfi
      simp only [decide_eq_true_eq] at hh
      have := lookup_of_mem hk hmem
      rw [hl, Option.some.injEq] at this
      apply hy
      cases x
      cases y
      simp_all
  · rw [QueryCache.cacheQuery_of_ne (viewR pre c) (t := .blake2s x) (completeS r v) (by simp)]
    refine viewR_congr_b pre y (fun _ => hrest _ (by simp) (by simp)) (fun p hp => ?_)
      (hrest _ (by simp) (by simp))
    exact hrest _ (by simpa using hp msg) (by simp)

/-- A step of the eager game at a compression of the adversary whose simulator step is a program
`p` that keeps the core runs `p` against the table. -/
theorem sem_comp_run (q : Compression.Query) (core : SimCore) (l : List TapePt)
    (c : tapeSpec.QueryCache) (p : OracleComp tapeSpec q.Out)
    (h : (simStep q).run core = (fun v => (v, core)) <$> p) :
    (sem progE (.inr (.inr q))).run ((core, l), c) =
      (fun r => (r.1, ((core, l), r.2))) <$> (simulateQ tapeSpec.randomOracle p).run c := by
  rw [sem_inr_run]
  simp only [progE, StateT.run_mk, simulateQ_bind, StateT.run_bind, simulateQ_pure,
    StateT.run_pure, bind_assoc, pure_bind]
  rw [h, simulateQ_map, StateT.run_map]
  simp

/-- A step of the eager game at a BLAKE2s compression of the adversary runs `progS` against the
table. -/
theorem sem_comp_s_run (x : Input UInt32) (core : SimCore) (l : List TapePt)
    (c : tapeSpec.QueryCache) :
    (sem progE (.inr (.inr (.blake2s x)))).run ((core, l), c) =
      ((fun r => (r.1, ((core, l), r.2))) <$>
        (simulateQ tapeSpec.randomOracle (progS core.pre x)).run c :
          ProbComp (Vector UInt32 8 × GState)) :=
  sem_comp_run (.blake2s x) core l c (progS core.pre x) (stepS_run x core)

/-- The own answer at a BLAKE2s compression is one query to the table. -/
theorem run_tOwnS (x : Input UInt32) (c : tapeSpec.QueryCache) :
    (simulateQ tapeSpec.randomOracle (tOwnS x)).run c =
      (tapeSpec.randomOracle (ownPt (.blake2s x))).run c :=
  congrArg (fun m => StateT.run m c)
    (simulateQ_spec_query (impl := tapeSpec.randomOracle) (ownPt (.blake2s x)))

/-- A step that queries the own answer at a BLAKE2s compression that `viewR` reads as that own
answer, read through `viewR`, is the query of the compression table. -/
theorem dist_own (pre : List (Vector UInt32 16 × Vector UInt32 8)) (c : tapeSpec.QueryCache)
    (x : Input UInt32)
    (hv : ∀ c : tapeSpec.QueryCache, viewR pre c (.blake2s x) = c (ownPt (.blake2s x))) :
    ((fun r => (r.1, viewR pre r.2)) <$> (simulateQ tapeSpec.randomOracle (tOwnS x)).run c :
      ProbComp (Vector UInt32 8 × compSpec.QueryCache)) =
      (compSpec.randomOracle (.blake2s x)).run (viewR pre c) := by
  rw [run_tOwnS, randomOracle.run_eq, randomOracle.run_eq, hv c]
  rcases h : c (ownPt (.blake2s x)) with _ | u
  · dsimp only
    refine (map_bind _ _ _).trans (bind_congr fun u => ?_)
    exact (map_pure _ _).trans (congrArg pure (Prod.ext rfl (viewR_own pre c x u hv)))
  · exact map_pure _ _

/-- The coupling at a rerouted BLAKE2s compression: a uniform BLAKE2s answer completed with an
independent uniform own answer is a uniform answer of the compression table. -/
theorem couple_s (C : compSpec.QueryCache) (x : Input UInt32) :
    ((do
      let r ← $ᵗ Node
      let v ← $ᵗ Vector UInt32 8
      pure (completeS r v, C.cacheQuery (.blake2s x) (completeS r v))) :
        ProbComp (Vector UInt32 8 × compSpec.QueryCache)) =ᵈ
    ((do
      let u ← $ᵗ Vector UInt32 8
      pure (u, C.cacheQuery (.blake2s x) u)) :
        ProbComp (Vector UInt32 8 × compSpec.QueryCache)) := by
  have h := completeS_evalDistEq.map (fun p => (p.2, C.cacheQuery (.blake2s x) p.2))
  simpa only [map_bind, map_pure] using h

/-- The BLAKE2s answer at a message is one query to the table. -/
theorem run_tFinS (msg : Bytes) (c : tapeSpec.QueryCache) :
    (simulateQ tapeSpec.randomOracle (tFinS msg)).run c =
      (tapeSpec.randomOracle (.inl (.blake2s msg))).run c :=
  congrArg (fun m => StateT.run m c)
    (simulateQ_spec_query (impl := tapeSpec.randomOracle) (.inl (.blake2s msg)))

/-- A rerouted BLAKE2s compression of the simulator, read through `viewR`, is equal in distribution
to the query of the compression table, when the BLAKE2s answer and the own answer are both in the
table or both absent. -/
theorem dist_reroute (pre : List (Vector UInt32 16 × Vector UInt32 8)) (c : tapeSpec.QueryCache)
    (x : Input UInt32) (msg : Bytes)
    (hpair : c (.inl (.blake2s msg)) = none ↔ c (ownPt (.blake2s x)) = none)
    (hv : viewR pre c (.blake2s x) = (c (.inl (.blake2s msg))).bind fun r =>
      (c (ownPt (.blake2s x))).map fun v => completeS r v)
    (hupd : ∀ r v, viewR pre ((c.cacheQuery (.inl (.blake2s msg)) r).cacheQuery
      (ownPt (.blake2s x)) v) = (viewR pre c).cacheQuery (.blake2s x) (completeS r v)) :
    ((fun r => (r.1, viewR pre r.2)) <$> (simulateQ tapeSpec.randomOracle (do
      let r ← tFinS msg
      let v ← tOwnS x
      pure (completeS r v))).run c : ProbComp (Vector UInt32 8 × compSpec.QueryCache)) =ᵈ
      (compSpec.randomOracle (.blake2s x)).run (viewR pre c) := by
  simp only [simulateQ_bind, StateT.run_bind, run_tFinS]
  rw [randomOracle.run_eq, randomOracle.run_eq, hv]
  rcases h1 : c (.inl (.blake2s msg)) with _ | r
  · have h2 : c (ownPt (.blake2s x)) = none := hpair.1 h1
    dsimp only
    erw [bind_assoc, map_bind]
    refine (EvalDistEq.bind_right _ fun r => ?_).trans (couple_s (viewR pre c) x)
    have h2' : (c.cacheQuery (.inl (.blake2s msg)) r) (ownPt (.blake2s x)) = none := by
      rw [QueryCache.cacheQuery_of_ne c r (by simp)]
      exact h2
    erw [pure_bind]
    dsimp only
    rw [run_tOwnS, randomOracle.run_eq, h2']
    dsimp only [OracleSpec.add_apply_inr, OracleSpec.add_apply_inl, compSpec,
      Compression.Query.Out, Point.Out]
    rw [bind_assoc]
    erw [map_bind]
    refine EvalDistEq.bind_right _ fun v => ?_
    erw [pure_bind, simulateQ_pure, StateT.run_pure, map_pure]
    dsimp only
    rw [hupd r v]
  · rcases h2 : c (ownPt (.blake2s x)) with _ | v
    · exact absurd (hpair.2 h2) (by simp [h1])
    · dsimp only
      erw [pure_bind, run_tOwnS, randomOracle.run_eq, h2]
      dsimp only
      erw [pure_bind, simulateQ_pure, StateT.run_pure, map_pure]
      exact EvalDistEq.rfl

/-- A BLAKE2s compression of the simulator, read through `viewR`, is equal in distribution to the
query of the compression table, for presampled values with distinct blocks and distinct values
and a table whose BLAKE2s answers after a presampled block are present exactly when the own
answers at their final compressions are. -/
theorem dist_progS (pre : List (Vector UInt32 16 × Vector UInt32 8)) (c : tapeSpec.QueryCache)
    (x : Input UInt32) (hk : (pre.map Prod.fst).Nodup) (hn : (pre.map Prod.snd).Nodup)
    (hpair : ∀ msg b m₂ h, (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂] →
      pre.lookup b = some h →
      (c (.inl (.blake2s msg)) = none ↔
        c (ownPt (.blake2s ⟨h, m₂, counter msg.size, true⟩)) = none)) :
    ((fun r => (r.1, viewR pre r.2)) <$> (simulateQ tapeSpec.randomOracle (progS pre x)).run c :
      ProbComp (Vector UInt32 8 × compSpec.QueryCache)) =ᵈ
      (compSpec.randomOracle (.blake2s x)).run (viewR pre c) := by
  by_cases h1 : x.h = initState 0 32 ∧ x.t = counter 64 ∧ x.f = false
  · rcases hl : pre.lookup x.m with _ | v
    · have hp : progS pre x = tOwnS x := by simp [progS, h1, hl]
      rw [hp, dist_own pre c x fun c => by simp [viewR, h1, hl]]
      exact EvalDistEq.rfl
    · have hp : progS pre x = pure v := by simp [progS, h1, hl]
      have hv : viewR pre c (.blake2s x) = some v := by simp [viewR, h1, hl]; rfl
      rw [hp, randomOracle.run_eq, hv]
      exact EvalDistEq.rfl
  · by_cases hf : x.f = true
    · rcases hfi : pre.find? (fun e => decide (e.2 = x.h)) with _ | ⟨b, hb⟩
      · have hp : progS pre x = tOwnS x := by simp [progS, hf, hfi]
        rw [hp, dist_own pre c x fun c => by simp [viewR, hf, hfi]]
        exact EvalDistEq.rfl
      · rcases hd : decodeFinal 0 [b] x.m x.t with _ | ⟨k, msg⟩
        · have hp : progS pre x = tOwnS x := by simp [progS, hf, hfi, hd]
          rw [hp, dist_own pre c x fun c => by simp [viewR, hf, hfi, hd]]
          exact EvalDistEq.rfl
        · obtain ⟨hks, hbl, hct⟩ := decodeFinal_sound hd
          obtain rfl : k = #[] := Array.eq_empty_of_size_eq_zero hks
          simp only [List.cons_append, List.nil_append, ↓reduceIte] at hbl hct
          have hmem := List.mem_of_find?_eq_some hfi
          have hh := List.find?_some hfi
          simp only [decide_eq_true_eq] at hh
          subst hh
          have hl : pre.lookup b = some x.h := lookup_of_mem hk hmem
          have hx : (⟨x.h, x.m, counter msg.size, true⟩ : Input UInt32) = x := by
            cases x
            simp_all
          have hpair' := hpair msg b x.m x.h hbl hl
          rw [hx] at hpair'
          have hp : progS pre x = (do
              let r ← tFinS msg
              let v ← tOwnS x
              pure (completeS r v)) := by
            simp [progS, hf, hfi, hd]
          rw [hp]
          refine dist_reroute pre c x msg hpair' ?_ fun r v => ?_
          · simp [viewR, hf, hfi, hd]
            rfl
          · refine viewR_pair hk hn hbl hct.symm hf hl ?_ ?_ ?_
            · rw [QueryCache.cacheQuery_of_ne _ v (by simp), QueryCache.cacheQuery_self]
              rfl
            · exact QueryCache.cacheQuery_self _ _ v
            · intro e he1 he2
              rw [QueryCache.cacheQuery_of_ne _ v he2, QueryCache.cacheQuery_of_ne _ r he1]
    · have hf' : x.f = false := by simpa using hf
      have h1' : ¬ (x.h = initState 0 32 ∧ x.t = counter 64) := fun h => h1 ⟨h.1, h.2, hf'⟩
      have hp : progS pre x = tOwnS x := by simp [progS, h1', hf']
      rw [hp, dist_own pre c x fun c => by simp [viewR, h1', hf']]
      exact EvalDistEq.rfl

/-! ## Honest BLAKE2s hashes -/

/-- The composed BLAKE2s hash of a message of two blocks: the compression of the first block over
the initial state, then the final compression of the second block. -/
theorem query_blake2s_eq {msg : Bytes} {b m₂ : Vector UInt32 16}
    (hbl : (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂]) :
    (Hashes.compression : Hashes (OracleComp Compression.gameSpec)).query (.blake2s msg) = (do
      let h ← compressS ⟨initState 0 32, b, counter 64, false⟩
      let y ← compressS ⟨h, m₂, counter msg.size, true⟩
      pure (first20s y)) := by
  simp only [Hashes.query, Hashes.compression, hashWith, BLAKE2With, hbl, Array.size_empty,
    ↓reduceIte, compressBlocksWith.eq_3 _ _ _ _ _ _ (List.cons_ne_nil m₂ []), Nat.zero_add,
    bind_assoc, pure_bind]
  rfl

/-- A BLAKE2s compression is one query to the lazily sampled compression function. -/
theorem run_compressS (q : Input UInt32) (C : compSpec.QueryCache) :
    (simulateQ compSpec.romImpl (compressS q : OracleComp Compression.gameSpec _)).run C =
      (compSpec.randomOracle (.blake2s q)).run C :=
  congrArg (fun m => StateT.run m C)
    (roSim.simulateQ_HasQuery_query (ro := compSpec.randomOracle) (.blake2s q))

/-- The compression experiment at an honest BLAKE2s hash of a message of two blocks: two queries
to the compression function and the first 20 digest bytes of the second answer. -/
theorem implR_hon_run {msg : Bytes} {b m₂ : Vector UInt32 16}
    (hbl : (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂]) (C : compSpec.QueryCache) :
    (implR (.inr (.inl (.blake2s msg)))).run C =
      (compSpec.randomOracle (.blake2s ⟨initState 0 32, b, counter 64, false⟩)).run C >>=
        fun z => (compSpec.randomOracle (.blake2s ⟨z.1, m₂, counter msg.size, true⟩)).run z.2 >>=
          fun w => pure (first20s w.1, w.2) := by
  have h : implR (.inr (.inl (.blake2s msg))) =
      simulateQ compSpec.romImpl (Hashes.compression.query (.blake2s msg)) := rfl
  rw [h, query_blake2s_eq hbl, simulateQ_bind, StateT.run_bind, run_compressS]
  refine bind_congr fun z => ?_
  rw [simulateQ_bind, StateT.run_bind, run_compressS]
  refine bind_congr fun w => ?_
  erw [simulateQ_pure, StateT.run_pure]
  rfl

/-- A step of the eager game at an honest hash queries the entries of `pts`, then the answer. -/
theorem sem_hon_run (p : Point) (core : SimCore) (l : List TapePt) (c : tapeSpec.QueryCache) :
    (sem progE (.inr (.inl p))).run ((core, l), c) =
      (fun r => (r.1, ((core, l), r.2))) <$> (simulateQ tapeSpec.randomOracle
        (tapeSpec.queryAll (pts core.pre p) >>= fun _ => tFin p)).run c := by
  rw [sem_inr_run]
  simp only [progE, StateT.run_mk, simulateQ_bind, StateT.run_bind, simulateQ_pure,
    StateT.run_pure, bind_assoc, pure_bind]
  simp [map_eq_bind_pure_comp]

/-- The answer at a point is one query to the table. -/
theorem run_tFin (p : Point) (c : tapeSpec.QueryCache) :
    (simulateQ tapeSpec.randomOracle (tFin p)).run c = (tapeSpec.randomOracle (.inl p)).run c :=
  congrArg (fun m => StateT.run m c)
    (simulateQ_spec_query (impl := tapeSpec.randomOracle) (.inl p))

/-- Querying one entry before a program is one query to the table, then the program. -/
theorem run_queryAll_one (e : TapePt) {α : Type} (oa : OracleComp tapeSpec α)
    (c : tapeSpec.QueryCache) :
    (simulateQ tapeSpec.randomOracle (tapeSpec.queryAll [e] >>= fun _ => oa)).run c =
      (tapeSpec.randomOracle e).run c >>= fun z =>
        (simulateQ tapeSpec.randomOracle oa).run z.2 := by
  simp [simulateQ_bind, StateT.run_bind]

/-- After a query to the table, the table has the answer at the query. -/
theorem mem_support_ro {t : TapePt} {c : tapeSpec.QueryCache}
    {z : tapeSpec.Range t × tapeSpec.QueryCache}
    (hz : z ∈ support ((tapeSpec.randomOracle t).run c)) : z.2 t = some z.1 := by
  rw [QueryImpl.withCaching_run_eq_cacheQuery uniformSampleImpl hz]
  exact QueryCache.cacheQuery_self _ _ _

/-- At a message of two blocks whose first block is presampled, `pts` is the own answer at its
final compression. -/
theorem pts_blake2s_one {pre : List (Vector UInt32 16 × Vector UInt32 8)} {msg : Bytes}
    {b m₂ : Vector UInt32 16} {h : Vector UInt32 8}
    (hbl : (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂]) (hl : pre.lookup b = some h) :
    pts pre (.blake2s msg) = [ownPt (.blake2s ⟨h, m₂, counter msg.size, true⟩)] := by
  simp [pts, hbl, hl]

/-- At a message that is not a call of F, H or G of the key, `pts` is empty. -/
theorem pts_blake2s_nil {S : Node} {pre : List (Vector UInt32 16 × Vector UInt32 8)}
    {msg : Bytes} (hpre : pre.map Prod.fst = firstBlocks S) (hg : ¬ Good2s S msg) :
    pts pre (.blake2s msg) = [] := by
  simp only [pts]
  split
  · next b m₂ hbl =>
    split
    · next h hl =>
      refine absurd ⟨b, m₂, hbl, ?_⟩ hg
      rw [← hpre]
      exact List.mem_map.2 ⟨(b, h), mem_of_lookup hl, rfl⟩
    · rfl
  · rfl

/-- The coupling at an honest BLAKE2s hash: a uniform own answer and an independent uniform
BLAKE2s answer, completed, are a uniform answer of the compression table and its first 20 digest
bytes. -/
theorem couple_hon (C : compSpec.QueryCache) (x : Input UInt32) :
    ((do
      let v ← $ᵗ Vector UInt32 8
      let r ← $ᵗ Node
      pure (r, C.cacheQuery (.blake2s x) (completeS r v))) :
        ProbComp (Node × compSpec.QueryCache)) =ᵈ
    ((do
      let u ← $ᵗ Vector UInt32 8
      pure (first20s u, C.cacheQuery (.blake2s x) u)) :
        ProbComp (Node × compSpec.QueryCache)) := by
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  have h := completeS_evalDistEq.map (fun p => (p.1, C.cacheQuery (.blake2s x) p.2))
  simpa only [map_bind, map_pure] using h

/-- The step of the eager game at an honest BLAKE2s hash after a presampled block, read through
`viewR`, is equal in distribution to the final compression of the compression experiment, when
the BLAKE2s answer and the own answer are both in the table or both absent. -/
theorem dist_hon (pre : List (Vector UInt32 16 × Vector UInt32 8)) (c : tapeSpec.QueryCache)
    (x : Input UInt32) (msg : Bytes)
    (hpair : c (.inl (.blake2s msg)) = none ↔ c (ownPt (.blake2s x)) = none)
    (hv : viewR pre c (.blake2s x) = (c (.inl (.blake2s msg))).bind fun r =>
      (c (ownPt (.blake2s x))).map fun v => completeS r v)
    (hupd : ∀ v r, viewR pre ((c.cacheQuery (ownPt (.blake2s x)) v).cacheQuery
      (.inl (.blake2s msg)) r) = (viewR pre c).cacheQuery (.blake2s x) (completeS r v)) :
    ((fun r => (r.1, viewR pre r.2)) <$> (simulateQ tapeSpec.randomOracle
      (tapeSpec.queryAll [ownPt (.blake2s x)] >>= fun _ => tFin (.blake2s msg))).run c :
        ProbComp (Node × compSpec.QueryCache)) =ᵈ
      ((compSpec.randomOracle (.blake2s x)).run (viewR pre c) >>=
        fun w => pure (first20s w.1, w.2) : ProbComp (Node × compSpec.QueryCache)) := by
  rw [run_queryAll_one, randomOracle.run_eq, randomOracle.run_eq, hv]
  rcases h2 : c (ownPt (.blake2s x)) with _ | v
  · have h1 : c (.inl (.blake2s msg)) = none := hpair.2 h2
    rw [h1]
    dsimp only [OracleSpec.add_apply_inr, OracleSpec.add_apply_inl, compSpec,
      Compression.Query.Out, Point.Out, Option.bind_none]
    simp only [bind_assoc, pure_bind]
    rw [map_bind]
    refine (EvalDistEq.bind_right _ fun v => ?_).trans (couple_hon (viewR pre c) x)
    have h1' : (c.cacheQuery (ownPt (.blake2s x)) v) (.inl (.blake2s msg)) = none := by
      rw [QueryCache.cacheQuery_of_ne c (t := ownPt (.blake2s x)) v (by simp)]
      exact h1
    erw [run_tFin]
    rw [randomOracle.run_eq, h1']
    dsimp only [OracleSpec.add_apply_inr, OracleSpec.add_apply_inl, Point.Out]
    erw [map_bind]
    refine EvalDistEq.bind_right _ fun r => ?_
    erw [map_pure]
    dsimp only
    rw [hupd v r]
  · rcases h1 : c (.inl (.blake2s msg)) with _ | r
    · exact absurd (hpair.1 h1) (by simp [h2])
    · dsimp only
      erw [pure_bind]
      rw [run_tFin, randomOracle.run_eq, h1]
      dsimp only
      erw [map_pure, pure_bind, first20s_completeS]

/-- The presampled first blocks of a state of the invariant are distinct. -/
theorem pre_nodup {S : Node} {s : GState} (hs : InvE S s) : (s.1.1.pre.map Prod.fst).Nodup := by
  rw [hs.pre_fst, firstBlocks_eq]
  exact List.nodup_dedup _

end DomS

/-- **The domination at uniform sampling.** Both steps sample one value and keep their states. -/
theorem domE_unif (S : Node) (n : ℕ) (s : GState) (_hs : InvE S s)
    (_hb : ¬ BadE S s) (Q : xSpec.Range (.inl n) × compSpec.QueryCache → Prop) :
    Pr{let z ← (sem progE (.inl n)).run s}[Q (z.1, viewE z.2) ∧ ¬ BadE S z.2] ≤
      Pr{let z ← (implR (.inl n)).run (viewE s)}[Q z] := by
  refine DomS.dom_of_evalDistEq ?_ Q
  rw [sem_inl_run, DomS.implR_inl_run]
  simp

/-- **The domination at a BLAKE2s compression of the adversary.** The step of the eager game is
the step of the simulator, which reads the presampled values and the entries of the table that
`viewE` reads at the compression; read through `viewE`, it is equal in distribution to the query
of the compression table. -/
theorem domE_advS (S : Node) (x : Input UInt32) (s : GState) (hs : InvE S s)
    (_hb : ¬ BadE S s)
    (Q : xSpec.Range (.inr (.inr (.blake2s x))) × compSpec.QueryCache → Prop) :
    Pr{let z ← (sem progE (.inr (.inr (.blake2s x)))).run s}[
        Q (z.1, viewE z.2) ∧ ¬ BadE S z.2] ≤
      Pr{let z ← (implR (.inr (.inr (.blake2s x)))).run (viewE s)}[Q z] := by
  refine DomS.dom_of_evalDistEq ?_ Q
  obtain ⟨⟨core, l⟩, c⟩ := s
  rw [DomS.sem_comp_s_run, DomS.implR_comp_run]
  erw [Functor.map_map]
  exact DomS.dist_progS core.pre c x (DomS.pre_nodup hs) hs.pre_snd hs.pair

/-- **The domination at an honest BLAKE2s hash.** For a message that is not a call of F, H or G
of the key, the final table has the BLAKE2s answer at the message, which is the bad event. For a
call of F, H or G, the first compression of the composed hash reads the presampled value of the
first block, and the eager game samples the own answer at the final compression and the BLAKE2s
answer exactly when the compression experiment samples the final compression; the completed
answer couples the two. -/
theorem domE_honS (S : Node) (msg : Bytes) (s : GState) (hs : InvE S s)
    (_hb : ¬ BadE S s)
    (Q : xSpec.Range (.inr (.inl (.blake2s msg))) × compSpec.QueryCache → Prop) :
    Pr{let z ← (sem progE (.inr (.inl (.blake2s msg)))).run s}[
        Q (z.1, viewE z.2) ∧ ¬ BadE S z.2] ≤
      Pr{let z ← (implR (.inr (.inl (.blake2s msg)))).run (viewE s)}[Q z] := by
  obtain ⟨⟨core, l⟩, c⟩ := s
  have hpre : core.pre.map Prod.fst = firstBlocks S := hs.pre_fst
  by_cases hg : Good2s S msg
  · obtain ⟨b, m₂, hbl, hbS⟩ := hg
    rw [← hpre] at hbS
    obtain ⟨⟨b', h⟩, hmem, hb'⟩ := List.mem_map.1 hbS
    simp only at hb'
    subst b'
    have hk : (core.pre.map Prod.fst).Nodup := DomS.pre_nodup hs
    have hn : (core.pre.map Prod.snd).Nodup := hs.pre_snd
    have hl : core.pre.lookup b = some h := DomS.lookup_of_mem hk hmem
    have hdec : decodeFinal 0 [b] m₂ (counter msg.size) = some (#[], msg) := by
      have := decodeFinal_complete bb_lt_s (key := #[]) (msg := msg) (by simp)
        (P := [b]) (m := m₂) hbl
      simpa using this
    have hfirst :
        viewR core.pre c (.blake2s ⟨initState 0 32, b, counter 64, false⟩) = some h := by
      simp [viewR, hl]
      rfl
    refine DomS.dom_of_evalDistEq ?_ Q
    rw [DomS.sem_hon_run, DomS.pts_blake2s_one hbl hl, DomS.implR_hon_run hbl]
    erw [Functor.map_map]
    simp only [viewE]
    rw [randomOracle.run_eq, hfirst]
    erw [pure_bind]
    refine DomS.dist_hon core.pre c ⟨h, m₂, counter msg.size, true⟩ msg
      (hs.pair msg b m₂ h hbl hl) ?_ fun v r => ?_
    · simp [viewR, DomS.find?_of_mem hn hmem, hdec]
      rfl
    · refine DomS.viewR_pair hk hn hbl rfl rfl hl (QueryCache.cacheQuery_self _ _ r) ?_ ?_
      · exact (QueryCache.cacheQuery_of_ne _ (t := (.inl (.blake2s msg) : TapePt)) r
          (by simp)).trans (QueryCache.cacheQuery_self c _ v)
      · intro e he1 he2
        rw [QueryCache.cacheQuery_of_ne _ r he1, QueryCache.cacheQuery_of_ne c v he2]
  · refine le_trans (le_of_eq ?_) zero_le
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun z hz hQ => hQ.2 ?_
    rw [DomS.sem_hon_run, DomS.pts_blake2s_nil hpre hg] at hz
    simp only [support_map, Set.mem_image, OracleSpec.queryAll_nil, pure_bind] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    rw [DomS.run_tFin] at hr
    refine Or.inr (Or.inr ⟨msg, ?_, hg⟩)
    rw [DomS.mem_support_ro hr]
    exact Option.some_ne_none _

end ROM.B6C
