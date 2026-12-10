import ROM.B6CInv

/-!
# B6-C: the invariant of the eager game is preserved

Every step of the eager game `progE` (`ROM/B6CGames.lean`), from a state of the invariant `InvE`
(`ROM/B6CInv.lean`), ends in a state of the invariant. No bad event is needed.

Plan: `fv/plans/stretch-b6.md` (in Lean: the proof of the simulation bound).

- `InvP.Step`, `InvP.invE_of_step`: a step of the table that adds the entries of a list, and
  the invariant after it from the facts about the added entries. The table only grows and the
  presampled values never change, so the old facts carry over.
- `InvP.invE_hash`, `InvP.invE_stepS`, `InvP.invE_stepB`: the invariant after an honest hash,
  after a BLAKE2s compression and after a BLAKE2b compression of the simulator.
- `preservesInv_invE`: **every step of `sem progE` preserves `InvE S`.**
-/

open OracleSpec OracleComp ENNReal

namespace ROM.B6C.InvP

open Surface Surface.Spec Surface.Blake2 Surface.Compression

/-- A step of a table: it only grows, it has every entry of `T`, and an entry it has that the old
table lacks is one of `T`. -/
def Step (c c' : tapeSpec.QueryCache) (T : List TapePt) : Prop :=
  c ≤ c' ∧ (∀ t ∈ T, c' t ≠ none) ∧ ∀ t, c' t ≠ none → c t ≠ none ∨ t ∈ T

/-- After a step, an entry is absent exactly when it was absent and is not one of the added
entries. -/
theorem Step.eq_none_iff {c c' : tapeSpec.QueryCache} {T : List TapePt} (h : Step c c' T)
    (t : TapePt) : c' t = none ↔ c t = none ∧ t ∉ T := by
  constructor
  · intro ht
    refine ⟨?_, fun hT => h.2.1 t hT ht⟩
    cases hc : c t with
    | none => rfl
    | some v => exact absurd (h.1 hc) (by simp [ht])
  · rintro ⟨hc, hT⟩
    by_contra hne
    rcases h.2.2 t hne with h' | h'
    · exact h' hc
    · exact hT h'

/-- Two steps in a row add the entries of both. -/
theorem Step.trans {c₁ c₂ c₃ : tapeSpec.QueryCache} {T₁ T₂ : List TapePt} (h₁ : Step c₁ c₂ T₁)
    (h₂ : Step c₂ c₃ T₂) : Step c₁ c₃ (T₁ ++ T₂) := by
  refine ⟨h₁.1.trans h₂.1, fun t ht => ?_, fun t ht => ?_⟩
  · rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (h₁.2.1 t ht)
      rw [h₂.1 hv]
      exact Option.some_ne_none v
    · exact h₂.2.1 t ht
  · rcases h₂.2.2 t ht with h | h
    · rcases h₁.2.2 t h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_append_left _ h')
    · exact Or.inr (List.mem_append_right _ h)

/-- One query to the lazily sampled table records its answer and changes no other entry. -/
theorem eq_of_mem_query {t : TapePt} {c : tapeSpec.QueryCache}
    {z : tapeSpec.Range t × tapeSpec.QueryCache}
    (hz : z ∈ support ((simulateQ tapeSpec.randomOracle
      (liftM (tapeSpec.query t) : OracleComp tapeSpec _)).run c)) :
    z.2 = c.cacheQuery t z.1 := by
  rw [simulateQ_spec_query] at hz
  exact QueryImpl.withCaching_run_eq_cacheQuery _ hz

/-- One query to the lazily sampled table is a step that adds its entry, with the answer. -/
theorem step_query {t : TapePt} {c : tapeSpec.QueryCache}
    {z : tapeSpec.Range t × tapeSpec.QueryCache}
    (hz : z ∈ support ((simulateQ tapeSpec.randomOracle
      (liftM (tapeSpec.query t) : OracleComp tapeSpec _)).run c)) :
    Step c z.2 [t] ∧ z.2 t = some z.1 := by
  have h := eq_of_mem_query hz
  rw [simulateQ_spec_query] at hz
  refine ⟨⟨QueryImpl.withCaching_cache_le _ _ _ _ hz, ?_, fun t' ht' => ?_⟩,
    QueryImpl.withCaching_run_caches _ _ _ _ hz⟩
  · simp [h]
  · by_cases e : t' = t
    · exact Or.inr (by simp [e])
    · rw [h, QueryCache.cacheQuery_of_ne _ _ e] at ht'
      exact Or.inl ht'

/-- The queries to the lazily sampled table at the entries of a list are a step that adds them.
-/
theorem step_queryAll {l : List TapePt} {c : tapeSpec.QueryCache}
    {w : Unit × tapeSpec.QueryCache}
    (hw : w ∈ support ((simulateQ tapeSpec.randomOracle (tapeSpec.queryAll l)).run c)) :
    Step c w.2 l := by
  obtain ⟨hle, hiff⟩ := QueryImpl.withCaching_queryAll_le_and_isSome_iff _ hw
  refine ⟨hle, fun t ht => ?_, fun t ht => ?_⟩
  · rw [← Option.isSome_iff_ne_none, hiff]
    exact Or.inr ht
  · rw [← Option.isSome_iff_ne_none] at ht ⊢
    exact (hiff t).1 ht


/-- The invariant after a step of the table with the entries `T`, from a core with the same
presampled values, given the facts about the new entries. -/
theorem invE_of_step {S : Node} {core core' : SimCore} {l l' : List TapePt}
    {c c' : tapeSpec.QueryCache} {T : List TapePt} (hs : InvE S ((core, l), c))
    (hpre : core'.pre = core.pre) (hT : Step c c' T)
    (hchains : ∀ h ch, core'.chains h = some ch → core.chains h = some ch ∨ IsCV c' ch h)
    (hmid : ∀ ch, midPt ch ∈ T → ch.2 ≠ [] ∧ ∃ u, IsCV c' (ch.1, ch.2.dropLast) u)
    (hfin : ∀ p, (∀ m, p ≠ .blake2s m) → .inl p ∈ T → ∃ u, IsCV c' (chainOf p) u)
    (hpair : ∀ msg b m₂ h, (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂] →
      core.pre.lookup b = some h →
      ((.inl (.blake2s msg) : TapePt) ∈ T ↔
        ownPt (.blake2s ⟨h, m₂, counter msg.size, true⟩) ∈ T)) :
    InvE S ((core', l'), c') where
  pre_fst := by rw [show core'.pre = core.pre from hpre]; exact hs.pre_fst
  pre_snd := by rw [show core'.pre = core.pre from hpre]; exact hs.pre_snd
  chains h ch hc := by
    rcases hchains h ch hc with h' | h'
    · exact isCV_mono hT.1 (hs.chains h ch h')
    · exact h'
  mid ch v hc := by
    rcases hT.2.2 (midPt ch) (by rw [show c' (midPt ch) = some v from hc]; simp) with h' | h'
    · obtain ⟨v', hv'⟩ := Option.ne_none_iff_exists'.1 h'
      obtain ⟨hne, u, hu⟩ := hs.mid ch v' hv'
      exact ⟨hne, u, isCV_mono hT.1 hu⟩
    · exact hmid ch h'
  fin p hp hc := by
    rcases hT.2.2 _ hc with h' | h'
    · obtain ⟨u, hu⟩ := hs.fin p hp h'
      exact ⟨u, isCV_mono hT.1 hu⟩
    · exact hfin p hp h'
  pair msg b m₂ h hb hl := by
    have hl' : core.pre.lookup b = some h := by rwa [← hpre]
    rw [hT.eq_none_iff, hT.eq_none_iff, hs.pair msg b m₂ h hb hl', hpair msg b m₂ h hb hl']


/-! ## The presampled values -/

/-- A presampled value that `lookup` finds is in the list. -/
theorem mem_of_lookup {pre : List (Vector UInt32 16 × Vector UInt32 8)} {b : Vector UInt32 16}
    {v : Vector UInt32 8} (h : pre.lookup b = some v) : (b, v) ∈ pre := by
  induction pre with
  | nil => cases h
  | cons e es ih =>
    obtain ⟨k, v'⟩ := e
    rw [List.lookup_cons] at h
    by_cases hb : b = k
    · subst hb
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · rw [show (b == k) = false by simpa using hb] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- For distinct first blocks, `lookup` finds the value of every pair of the list. -/
theorem lookup_of_mem {pre : List (Vector UInt32 16 × Vector UInt32 8)} {b : Vector UInt32 16}
    {v : Vector UInt32 8} (hn : (pre.map Prod.fst).Nodup) (h : (b, v) ∈ pre) :
    pre.lookup b = some v := by
  induction pre with
  | nil => cases h
  | cons e es ih =>
    obtain ⟨k, v'⟩ := e
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rw [List.lookup_cons]
    rcases List.mem_cons.1 h with h | h
    · cases h
      simp
    · have hb : b ≠ k := fun e => hn.1 ⟨(b, v), h, e⟩
      rw [show (b == k) = false by simpa using hb]
      exact ih hn.2 h

/-- For distinct values, two pairs of the list with one value have one first block. -/
theorem fst_eq_of_snd_eq {pre : List (Vector UInt32 16 × Vector UInt32 8)}
    (hn : (pre.map Prod.snd).Nodup) {b b' : Vector UInt32 16} {v : Vector UInt32 8}
    (h : (b, v) ∈ pre) (h' : (b', v) ∈ pre) : b = b' :=
  congrArg Prod.fst (List.inj_on_of_nodup_map hn h h' rfl)

/-- Under the invariant, the presampled first blocks are distinct. -/
theorem fst_nodup {S : Node} {s : GState} (hs : InvE S s) : (s.1.1.pre.map Prod.fst).Nodup := by
  rw [hs.pre_fst, firstBlocks_eq]
  exact List.nodup_dedup _

/-- Two messages of two blocks whose first blocks have one presampled value, whose second blocks
agree and whose counters agree are equal. -/
theorem msg_eq {pre : List (Vector UInt32 16 × Vector UInt32 8)}
    (hn : (pre.map Prod.snd).Nodup) {msg msg' : Bytes} {b b' m₂ : Vector UInt32 16}
    {h : Vector UInt32 8} (hb : (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂])
    (hl : pre.lookup b = some h) (hb' : (blocks #[] msg' : List (Vector UInt32 16)) = [b', m₂])
    (hl' : pre.lookup b' = some h) (hc : counter (W := UInt32) msg'.size = counter msg.size) :
    msg' = msg := by
  obtain rfl := fst_eq_of_snd_eq hn (mem_of_lookup hl) (mem_of_lookup hl')
  refine (blocks_inj bb_lt_s (key := #[]) (key' := #[]) rfl (by simp) (hb'.trans hb.symm)
    (by simpa using hc)).2

/-! ## The entries of an honest hash -/

/-- The entries of `midPts kk d`: the chains of the nonempty proper prefixes of `d`. -/
theorem mem_midPts {kk : ℕ} {d : List (Vector UInt64 16)} {t : TapePt} :
    t ∈ midPts kk d ↔ ∃ i < d.length - 1, t = midPt (kk, d.take (i + 1)) := by
  simp [midPts, eq_comm]

/-- A table that has every entry of `midPts kk d` has the chaining value of the prefix of each of
its chains. -/
theorem mid_of_midPts {c : tapeSpec.QueryCache} {kk : ℕ} (hkk : kk = 0 ∨ kk = 20 ∨ kk = 40)
    {d : List (Vector UInt64 16)} (hall : ∀ t ∈ midPts kk d, c t ≠ none) {ch : ChainPt}
    (h : midPt ch ∈ midPts kk d) : ch.2 ≠ [] ∧ ∃ u, IsCV c (ch.1, ch.2.dropLast) u := by
  obtain ⟨i, hi, he⟩ := mem_midPts.1 h
  obtain rfl : ch = (kk, d.take (i + 1)) := by simpa using he
  refine ⟨?_, ?_⟩
  · simp only [ne_eq, List.take_eq_nil_iff, not_or]
    exact ⟨by omega, by rintro rfl; simp at hi⟩
  · rw [List.dropLast_take (by omega)]
    rcases i with _ | j
    · exact ⟨initState kk 64, Or.inl ⟨by simp, hkk, rfl⟩⟩
    · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1
        (hall _ (mem_midPts.2 ⟨j, by omega, rfl⟩))
      exact ⟨u, Or.inr hu⟩

/-- A table that has every entry of `midPts kk d` has the chaining value of the chain of `d`
without its last block. -/
theorem fin_of_midPts {c : tapeSpec.QueryCache} {kk : ℕ} (hkk : kk = 0 ∨ kk = 20 ∨ kk = 40)
    {d : List (Vector UInt64 16)} (hall : ∀ t ∈ midPts kk d, c t ≠ none) (hd : d ≠ []) :
    ∃ u, IsCV c (kk, d.dropLast) u := by
  have hl : 0 < d.length := List.length_pos_iff.2 hd
  rw [List.dropLast_eq_take]
  rcases hn : d.length - 1 with _ | j
  · exact ⟨initState kk 64, Or.inl ⟨by simp, hkk, rfl⟩⟩
  · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1
      (hall _ (mem_midPts.2 ⟨j, by omega, rfl⟩))
    exact ⟨u, Or.inr hu⟩

/-- The entries of an honest BLAKE2b hash are the chaining values inside its chain, from an
initial state of key length 0, 20 or 40. -/
theorem pts_b (pre : List (Vector UInt32 16 × Vector UInt32 8)) {p : Point}
    (hp : ∀ m, p ≠ .blake2s m) :
    pts pre p = midPts (chainOf p).1 (blocks (keyMsg p).1 (keyMsg p).2) ∧
      ((chainOf p).1 = 0 ∨ (chainOf p).1 = 20 ∨ (chainOf p).1 = 40) := by
  cases p with
  | blake2s m => exact absurd rfl (hp m)
  | blake2b msg => simp [pts, chainOf, keyMsg]
  | blake2bKey40 key msg => simp [pts, chainOf, keyMsg]
  | blake2bKey20 key msg => simp [pts, chainOf, keyMsg]

/-- An entry of an honest BLAKE2s hash is the own answer at the final compression of its
message after a presampled first block. -/
theorem pts_s (pre : List (Vector UInt32 16 × Vector UInt32 8)) {msg : Bytes} {t : TapePt}
    (ht : t ∈ pts pre (.blake2s msg)) : ∃ b m₂ h,
      (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂] ∧ pre.lookup b = some h ∧
      t = ownPt (.blake2s ⟨h, m₂, counter msg.size, true⟩) := by
  rw [pts.eq_1] at ht
  split at ht
  · rename_i b m₂ hb
    split at ht
    · rename_i h hl
      exact ⟨b, m₂, h, hb, hl, by simpa using ht⟩
    · simp at ht
  · simp at ht

/-- The entries of an honest hash contain no hash entry. -/
theorem inl_not_mem_pts (pre : List (Vector UInt32 16 × Vector UInt32 8)) (p q : Point) :
    (.inl q : TapePt) ∉ pts pre p := by
  intro h
  by_cases hp : ∀ m, p ≠ .blake2s m
  · rw [(pts_b pre hp).1, mem_midPts] at h
    simp at h
  · push Not at hp
    obtain ⟨m, rfl⟩ := hp
    obtain ⟨_, _, _, _, _, h⟩ := pts_s pre h
    simp at h


/-! ## The cases of a step -/

/-- A computation over the table lifted to a step of the simulator keeps its core. -/
theorem mem_lift {α : Type} {oa : OracleComp tapeSpec α} {core : SimCore}
    {c : tapeSpec.QueryCache} {w : (α × SimCore) × tapeSpec.QueryCache}
    (hw : w ∈ support ((simulateQ tapeSpec.randomOracle
      ((liftM oa : StateT SimCore (OracleComp tapeSpec) α).run core)).run c)) :
    ∃ r ∈ support ((simulateQ tapeSpec.randomOracle oa).run c), w = ((r.1, core), r.2) := by
  simp only [liftM, monadLift, MonadLift.monadLift, StateT.run_lift, simulateQ_bind,
    simulateQ_pure, StateT.run_bind, StateT.run_pure, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hw
  exact hw

/-- The invariant after an honest hash. -/
theorem invE_hash {S : Node} {core : SimCore} {l : List TapePt} {c : tapeSpec.QueryCache}
    (hs : InvE S ((core, l), c)) (p : Point) {w : Unit × tapeSpec.QueryCache}
    (hw : w ∈ support ((simulateQ tapeSpec.randomOracle
      (tapeSpec.queryAll (pts core.pre p))).run c))
    {r : p.Out × tapeSpec.QueryCache}
    (hr : r ∈ support ((simulateQ tapeSpec.randomOracle (tFin p)).run w.2)) :
    InvE S ((core, l), r.2) := by
  have hT := (step_queryAll hw).trans (step_query (t := .inl p) hr).1
  have hall : ∀ t ∈ pts core.pre p, r.2 t ≠ none := fun t ht =>
    hT.2.1 t (List.mem_append_left _ ht)
  refine invE_of_step hs rfl hT (fun _ _ hc => Or.inl hc) ?_ ?_ ?_
  · intro ch hch
    rcases List.mem_append.1 hch with h | h
    · by_cases hp : ∀ m, p ≠ .blake2s m
      · obtain ⟨hpts, hkk⟩ := pts_b core.pre hp
        rw [hpts] at h hall
        exact mid_of_midPts hkk hall h
      · push Not at hp
        obtain ⟨m, rfl⟩ := hp
        obtain ⟨_, _, _, _, _, h⟩ := pts_s core.pre h
        simp at h
    · simp at h
  · intro p' hp' hin
    rcases List.mem_append.1 hin with h | h
    · exact absurd h (inl_not_mem_pts _ _ _)
    · obtain rfl : p' = p := by simpa using h
      obtain ⟨hpts, hkk⟩ := pts_b core.pre hp'
      rw [hpts] at hall
      exact fin_of_midPts hkk hall (blocks_ne_nil _ _)
  · intro msg b m₂ h hb hl
    simp only [List.mem_append, List.mem_singleton, inl_not_mem_pts, false_or]
    constructor
    · intro hp
      obtain rfl : p = .blake2s msg := by simpa [eq_comm] using hp
      left
      simp [pts, hb, hl]
    · rintro (h' | h')
      · by_cases hp : ∀ m, p ≠ .blake2s m
        · rw [(pts_b core.pre hp).1, mem_midPts] at h'
          simp at h'
        · push Not at hp
          obtain ⟨msg', rfl⟩ := hp
          obtain ⟨b', m₂', h₁, hb', hl', he⟩ := pts_s core.pre h'
          simp only [Sum.inr.injEq, Sum.inl.injEq, Query.blake2s.injEq, Input.mk.injEq,
            and_true] at he
          obtain ⟨rfl, rfl, hc⟩ := he
          rw [msg_eq hs.pre_snd hb hl hb' hl' hc.symm]
      · simp at h'


/-- The invariant after an own answer that is not the own answer at the final compression of a
BLAKE2s message after a presampled block. -/
theorem invE_own {S : Node} {core : SimCore} {l : List TapePt} {c : tapeSpec.QueryCache}
    (hs : InvE S ((core, l), c)) (q : Compression.Query)
    (hq : ∀ msg b m₂ h, (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂] →
      core.pre.lookup b = some h → q ≠ .blake2s ⟨h, m₂, counter msg.size, true⟩)
    {r : q.Out × tapeSpec.QueryCache}
    (hr : r ∈ support ((simulateQ tapeSpec.randomOracle (tOwn q)).run c)) :
    InvE S ((core, l), r.2) := by
  have hT := (step_query (t := ownPt q) hr).1
  refine invE_of_step hs rfl hT (fun _ _ hc => Or.inl hc) (fun _ h => by simp at h)
    (fun _ _ h => by simp at h) ?_
  intro msg b m₂ h hb hl
  simp only [List.mem_singleton, reduceCtorEq, false_iff]
  intro he
  exact hq msg b m₂ h hb hl (by simpa using he.symm)

/-- The decoder reads back a BLAKE2s message of two blocks from its second block and counter
after its first block. -/
theorem decode_s {msg : Bytes} {b m₂ : Vector UInt32 16}
    (hb : (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂]) :
    decodeFinal 0 [b] m₂ (counter (W := UInt32) msg.size) = some (#[], msg) := by
  have := decodeFinal_complete bb_lt_s (key := (#[] : Array UInt8)) (msg := msg) (P := [b])
    (m := m₂) (by simp) (by simpa using hb)
  simpa using this

/-- A pair that `find?` finds at the value `x.h` is in the list, with the value `x.h`. -/
theorem find_s {pre : List (Vector UInt32 16 × Vector UInt32 8)} {x : Input UInt32}
    {b : Vector UInt32 16} {v : Vector UInt32 8}
    (h : pre.find? (fun e => decide (e.2 = x.h)) = some (b, v)) : (b, x.h) ∈ pre := by
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  simp only [decide_eq_true_eq] at h2
  rwa [h2] at h1

/-- The invariant after a rerouted BLAKE2s compression. -/
theorem invE_reroute {S : Node} {core : SimCore} {l : List TapePt} {c : tapeSpec.QueryCache}
    (hs : InvE S ((core, l), c)) {x : Input UInt32} (hf : x.f = true) {b : Vector UInt32 16}
    {v : Vector UInt32 8} (hfind : core.pre.find? (fun e => decide (e.2 = x.h)) = some (b, v))
    {k msg' : Bytes} (hdec : decodeFinal 0 [b] x.m x.t = some (k, msg'))
    {r₁ : Node × tapeSpec.QueryCache}
    (hr₁ : r₁ ∈ support ((simulateQ tapeSpec.randomOracle (tFinS msg')).run c))
    {r₂ : Vector UInt32 8 × tapeSpec.QueryCache}
    (hr₂ : r₂ ∈ support ((simulateQ tapeSpec.randomOracle (tOwnS x)).run r₁.2)) :
    InvE S ((core, l), r₂.2) := by
  have hT := (step_query (t := .inl (.blake2s msg')) hr₁).1.trans
    (step_query (t := ownPt (.blake2s x)) hr₂).1
  refine invE_of_step hs rfl hT (fun _ _ hc => Or.inl hc) (fun _ h => by simp at h) ?_ ?_
  · intro p hp h
    simp only [List.cons_append, List.nil_append, List.mem_cons, Sum.inl.injEq,
      List.not_mem_nil, or_false, reduceCtorEq] at h
    exact absurd h (hp msg')
  · have hmem := find_s hfind
    obtain ⟨hk, hbl, hc⟩ := decodeFinal_sound hdec
    obtain rfl : k = #[] := Array.eq_empty_of_size_eq_zero hk
    simp only [↓reduceIte, List.cons_append, List.nil_append] at hc hbl
    intro msg b₀ m₂ h hb hl
    simp only [List.cons_append, List.nil_append, List.mem_cons, Sum.inl.injEq,
      Point.blake2s.injEq, List.not_mem_nil, or_false, reduceCtorEq, false_or, Sum.inr.injEq]
    constructor
    · rintro rfl
      rw [hb, List.cons.injEq, List.cons.injEq] at hbl
      obtain ⟨rfl, rfl, -⟩ := hbl
      have := lookup_of_mem (fst_nodup hs) hmem
      rw [hl, Option.some.injEq] at this
      subst this
      rw [hc]
      cases x
      simp_all
    · intro he
      simp only [Query.blake2s.injEq] at he
      subst he
      obtain rfl := fst_eq_of_snd_eq hs.pre_snd hmem (mem_of_lookup hl)
      exact (blocks_inj bb_lt_s (key := #[]) (key' := #[]) rfl (by simp) (hb.trans hbl.symm)
        (by simpa using hc.symm)).2


/-- The invariant after a BLAKE2s compression of the simulator, which keeps its core. -/
theorem invE_stepS {S : Node} {core : SimCore} {l : List TapePt} {c : tapeSpec.QueryCache}
    (hs : InvE S ((core, l), c)) (x : Input UInt32)
    {w : (Vector UInt32 8 × SimCore) × tapeSpec.QueryCache}
    (hw : w ∈ support ((simulateQ tapeSpec.randomOracle ((stepS x).run core)).run c)) :
    InvE S ((w.1.2, l), w.2) := by
  -- the own answer at a nonfinal compression
  have hnf : x.f = false → ∀ msg b m₂ h, (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂] →
      core.pre.lookup b = some h →
      Query.blake2s x ≠ .blake2s ⟨h, m₂, counter msg.size, true⟩ := by
    intro hf _ _ _ _ _ _ he
    simp only [Query.blake2s.injEq] at he
    subst he
    simp at hf
  unfold stepS at hw
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hw
  split_ifs at hw with h1 h2
  · split at hw
    · simp only [StateT.run_pure, simulateQ_pure, support_pure,
        Set.mem_singleton_iff] at hw
      subst hw
      exact hs
    · obtain ⟨r, hr, rfl⟩ := mem_lift hw
      exact invE_own hs _ (hnf h1.2.2) hr
  · split at hw
    · rename_i b v hfind
      split at hw
      · rename_i k msg' hdec
        simp only [StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure,
          support_bind, Set.mem_iUnion, exists_prop] at hw
        obtain ⟨i₁, hi₁, i₂, hi₂, hw⟩ := hw
        obtain ⟨r₁, hr₁, rfl⟩ := mem_lift hi₁
        obtain ⟨r₂, hr₂, rfl⟩ := mem_lift hi₂
        simp only [support_pure, Set.mem_singleton_iff] at hw
        subst hw
        exact invE_reroute hs h2 hfind hdec hr₁ hr₂
      · obtain ⟨r, hr, rfl⟩ := mem_lift hw
        refine invE_own hs _ ?_ hr
        rintro msg b₀ m₂ h hb hl he
        simp only [Query.blake2s.injEq] at he
        subst he
        obtain rfl := fst_eq_of_snd_eq hs.pre_snd (find_s hfind) (mem_of_lookup hl)
        rename_i hnone
        rw [decode_s hb] at hnone
        exact absurd hnone (by simp)
    · rename_i hfind
      obtain ⟨r, hr, rfl⟩ := mem_lift hw
      refine invE_own hs _ ?_ hr
      rintro msg b₀ m₂ h hb hl he
      simp only [Query.blake2s.injEq] at he
      subst he
      rw [List.find?_eq_none] at hfind
      exact hfind _ (mem_of_lookup hl) (by simp)
  · obtain ⟨r, hr, rfl⟩ := mem_lift hw
    exact invE_own hs _ (hnf (by simpa using h2)) hr


/-- The invariant after a rerouted BLAKE2b compression. -/
theorem invE_finB {S : Node} {core : SimCore} {l : List TapePt} {c : tapeSpec.QueryCache}
    (hs : InvE S ((core, l), c)) {x : Input UInt64} {kk : ℕ} {P : List (Vector UInt64 16)}
    (hch : core.chains x.h = some (kk, P)) {p : Point}
    (hp : ((decodeFinal kk P x.m x.t).bind fun km => pointB km.1 km.2) = some p)
    {r : Vector UInt64 8 × tapeSpec.QueryCache}
    (hr : r ∈ support ((simulateQ tapeSpec.randomOracle (finB p)).run c)) :
    InvE S ((core, l), r.2) := by
  simp only [finB, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hr
  obtain ⟨r', hr', rfl⟩ := hr
  have hT := (step_query (t := .inl p) hr').1
  obtain ⟨km, hkm, hpb⟩ := Option.bind_eq_some_iff.1 hp
  obtain ⟨hkey, hbl, -⟩ := decodeFinal_sound hkm
  obtain ⟨hkp, hpb', -⟩ := pointB_eq_some hpb
  refine invE_of_step hs rfl hT (fun _ _ hc => Or.inl hc) (fun _ h => by simp at h) ?_ ?_
  · intro p' _ h
    obtain rfl : p' = p := by simpa using h
    have hcp : chainOf p' = (kk, P) := by
      simp only [chainOf, hkp, hkey, hbl, List.dropLast_concat]
    rw [hcp]
    exact ⟨x.h, isCV_mono hT.1 (hs.chains _ _ hch)⟩
  · intro msg _ _ _ _ _
    simp only [List.mem_singleton, Sum.inl.injEq, reduceCtorEq, iff_false]
    exact fun e => hpb' msg e.symm

/-- The invariant after a BLAKE2b compression that extends a known chain. -/
theorem invE_mid {S : Node} {core core' : SimCore} {l : List TapePt} {c : tapeSpec.QueryCache}
    (hs : InvE S ((core, l), c)) {x : Input UInt64} {kk : ℕ} {P : List (Vector UInt64 16)}
    (hch : core.chains x.h = some (kk, P)) {r : Vector UInt64 8 × tapeSpec.QueryCache}
    (hr : r ∈ support ((simulateQ tapeSpec.randomOracle (tMid (kk, P ++ [x.m]))).run c))
    (hcore : core' = core ∨ core' =
      { pre := core.pre, chains := Function.update core.chains r.1 (some (kk, P ++ [x.m])) }) :
    InvE S ((core', l), r.2) := by
  obtain ⟨hT, hv⟩ := step_query (t := midPt (kk, P ++ [x.m])) hr
  have hpre : core'.pre = core.pre := by rcases hcore with rfl | rfl <;> rfl
  refine invE_of_step hs hpre hT ?_ ?_ (fun _ _ h => by simp at h) ?_
  · intro h ch hc
    rcases hcore with rfl | rfl
    · exact Or.inl hc
    · by_cases e : h = r.1
      · subst e
        simp only [Function.update_self, Option.some.injEq] at hc
        subst hc
        exact Or.inr (Or.inr hv)
      · dsimp only at hc
        rw [Function.update_of_ne e] at hc
        exact Or.inl hc
  · intro ch h
    obtain rfl : ch = (kk, P ++ [x.m]) := by simpa using h
    exact ⟨by simp, x.h, by simpa using isCV_mono hT.1 (hs.chains _ _ hch)⟩
  · intro _ _ _ _ _ _
    simp

/-- The invariant after a BLAKE2b compression of the simulator. -/
theorem invE_stepB {S : Node} {core : SimCore} {l : List TapePt} {c : tapeSpec.QueryCache}
    (hs : InvE S ((core, l), c)) (x : Input UInt64)
    {w : (Vector UInt64 8 × SimCore) × tapeSpec.QueryCache}
    (hw : w ∈ support ((simulateQ tapeSpec.randomOracle ((stepB x).run core)).run c)) :
    InvE S ((w.1.2, l), w.2) := by
  have hown : ∀ msg b m₂ h, (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂] →
      core.pre.lookup b = some h →
      Query.blake2b x ≠ .blake2s ⟨h, m₂, counter msg.size, true⟩ := by
    intros
    simp
  unfold stepB at hw
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hw
  split at hw
  · obtain ⟨r, hr, rfl⟩ := mem_lift hw
    exact invE_own hs _ hown hr
  · rename_i kk P hch
    split_ifs at hw with h1 h2
    · split at hw
      · rename_i p hp
        obtain ⟨r, hr, rfl⟩ := mem_lift hw
        exact invE_finB hs hch hp hr
      · obtain ⟨r, hr, rfl⟩ := mem_lift hw
        exact invE_own hs _ hown hr
    · simp only [StateT.run_bind, simulateQ_bind, support_bind, Set.mem_iUnion,
        exists_prop] at hw
      obtain ⟨i₁, hi₁, hw⟩ := hw
      obtain ⟨r, hr, rfl⟩ := mem_lift hi₁
      dsimp only at hw
      split_ifs at hw
      · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure, pure_bind,
          support_pure, Set.mem_singleton_iff] at hw
        subst hw
        exact invE_mid hs hch hr (Or.inr rfl)
      · simp only [StateT.run_pure, simulateQ_pure, support_pure,
          Set.mem_singleton_iff] at hw
        subst hw
        exact invE_mid hs hch hr (Or.inl rfl)
    · obtain ⟨r, hr, rfl⟩ := mem_lift hw
      exact invE_own hs _ hown hr

end ROM.B6C.InvP

namespace ROM.B6C

open Surface Surface.Spec InvP

/-- **The invariant of the eager game is preserved** by every step of `sem progE`. -/
theorem preservesInv_invE (S : Node) : QueryImpl.PreservesInv (sem progE) (InvE S) := by
  intro t s hs z hz
  obtain ⟨⟨core, l⟩, c⟩ := s
  rcases t with n | (p | (x | x))
  · rw [sem_inl_run] at hz
    simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hs
  · rw [sem_inr_run] at hz
    simp only [progE, StateT.run_mk, simulateQ_bind, simulateQ_pure, StateT.run_bind,
      StateT.run_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop] at hz
    obtain ⟨_, ⟨w, hw, r, hr, rfl⟩, rfl⟩ := hz
    exact invE_hash hs p hw hr
  · rw [sem_inr_run] at hz
    simp only [progE, StateT.run_mk, simulateQ_bind, simulateQ_pure, StateT.run_bind,
      StateT.run_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop] at hz
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hz
    exact invE_stepS hs x hw
  · rw [sem_inr_run] at hz
    simp only [progE, StateT.run_mk, simulateQ_bind, simulateQ_pure, StateT.run_bind,
      StateT.run_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
      exists_prop] at hz
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hz
    exact invE_stepB hs x hw

end ROM.B6C
