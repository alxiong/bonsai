import BonsaiProof.Compression.HiddenWalk

/-!
# Joint hidden inputs by splitting the compression domain

Run the walk and opening handlers on separate caches. Each handler keeps its own private
lookups and writes. For an adaptive program using both interfaces, we can internalize either
handler as local state and uniform sampling. Thus both existing deferred bounds apply to
the *same* joint ideal run. The intermediate run in the domination argument contributes
no query count.

The program using this interface must route ordinary queries consistently with the private
points. The theorem about the product alone makes no assertion about a shared cache.
-/

open OracleSpec OracleComp ENNReal

namespace BonsaiProof.Compression.Joint

open BonsaiSpec BonsaiSpec.Security BonsaiSpec.Security.Compression BonsaiProof.ROM

section Product

variable {ι κ σ τ α : Type} {S : OracleSpec ι} {T : OracleSpec κ}

/-- A handler with its own cache that passes through public randomness. -/
def Coins (h : QueryImpl (oSpec + S) (StateT σ ProbComp)) : Prop :=
  ∀ (n : ℕ) (s : σ), (h (.inl (.inl n))).run s =
    (·, s) <$> (unifSpec.query n : ProbComp _)

theorem run_coins {h : QueryImpl (oSpec + S) (StateT σ ProbComp)} (hc : Coins h)
    (p : ProbComp α) (s : σ) :
    (simulateQ h (liftM p : OracleComp (oSpec + S) α)).run s = (·, s) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n k ih =>
    rw [liftM_bind, simulateQ_bind, StateT.run_bind, map_bind]
    change (simulateQ h (liftM ((oSpec + S).query (.inl (.inl n))))).run s >>= _ = _
    rw [simulateQ_spec_query, hc]
    exact (bind_map_left _ _ _).trans (bind_congr fun u => ih u)

/-- The program chooses which component to query after each answer. -/
def pair (l : QueryImpl (oSpec + S) (StateT σ ProbComp))
    (r : QueryImpl (oSpec + T) (StateT τ ProbComp)) :
    QueryImpl ((oSpec + S) + (oSpec + T)) (StateT (σ × τ) ProbComp) :=
  ⟨fun t => match t with
    | .inl x => StateT.mk fun s => (fun z => (z.1, (z.2, s.2))) <$> (l x).run s.1
    | .inr x => StateT.mk fun s => (fun z => (z.1, (s.1, z.2))) <$> (r x).run s.2⟩

/-- Execute the right component locally, forwarding the left queries. -/
def keepLeft (S : OracleSpec ι) (r : QueryImpl (oSpec + T) (StateT τ ProbComp)) :
    QueryImpl ((oSpec + S) + (oSpec + T)) (StateT τ (OracleComp (oSpec + S))) :=
  ⟨fun t => match t with
    | .inl x => StateT.mk fun b => (·, b) <$> (liftM ((oSpec + S).query x) : OracleComp _ _)
    | .inr x => StateT.mk fun b => liftM ((r x).run b)⟩

def keepRight (T : OracleSpec κ) (l : QueryImpl (oSpec + S) (StateT σ ProbComp)) :
    QueryImpl ((oSpec + S) + (oSpec + T)) (StateT σ (OracleComp (oSpec + T))) :=
  ⟨fun t => match t with
    | .inl x => StateT.mk fun a => liftM ((l x).run a)
    | .inr x => StateT.mk fun a => (·, a) <$> (liftM ((oSpec + T).query x) : OracleComp _ _)⟩

variable {l : QueryImpl (oSpec + S) (StateT σ ProbComp)}
    {r : QueryImpl (oSpec + T) (StateT τ ProbComp)}
    (p : OracleComp ((oSpec + S) + (oSpec + T)) α)

theorem run_left (hc : Coins l) (a : σ) (b : τ) :
    (simulateQ (pair l r) p).run (a, b) =
      (fun z => (z.1.1, z.2, z.1.2)) <$> (simulateQ l ((simulateQ (keepLeft S r) p).run b)).run a := by
  induction p using OracleComp.inductionOn generalizing a b with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    cases t with
    | inl x =>
      simp only [pair, keepLeft, StateT.run_mk,
        simulateQ_map, simulateQ_spec_query, StateT.run_map, bind_map_left, map_bind]
      exact bind_congr fun z => ih z.1 z.2 b
    | inr x =>
      simp only [pair, keepLeft, StateT.run_mk, run_coins hc,
        bind_map_left, map_bind]
      exact bind_congr fun z => ih z.1 a z.2

theorem run_right (hc : Coins r) (a : σ) (b : τ) :
    (simulateQ (pair l r) p).run (a, b) =
      (fun z => (z.1.1, z.1.2, z.2)) <$> (simulateQ r ((simulateQ (keepRight T l) p).run a)).run b := by
  induction p using OracleComp.inductionOn generalizing a b with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    cases t with
    | inl x =>
      simp only [pair, keepRight, StateT.run_mk, run_coins hc,
        bind_map_left, map_bind]
      exact bind_congr fun z => ih z.1 z.2 b
    | inr x =>
      simp only [pair, keepRight, StateT.run_mk,
        simulateQ_map, simulateQ_spec_query, StateT.run_map, bind_map_left, map_bind]
      exact bind_congr fun z => ih z.1 a z.2

end Product

section Hidden

variable {I J Sct α : Type} [DecidableEq I] [DecidableEq J]
  (w : I → ℕ → Vector UInt32 8 → Input UInt32) (n : ℕ)
  (o : J → Sct → Input UInt32) (sec : J → Sct)

abbrev spec (I J Sct : Type) := owSpec I + ooSpec J Sct

theorem coins_realW : Coins (realW w n) := by
  intro k s
  rw [realW_run_inl, ownedRomImpl_run_inl, Functor.map_map]

theorem coins_idealW : Coins (idealW w n) := by
  intro k s
  rw [idealW_run_inl, ownedRomImpl_run_inl, Functor.map_map]

theorem coins_realO : Coins (realO o sec) := by
  intro k s
  rw [realO_run_inl, ownedRomImpl_run_inl, Functor.map_map]

theorem coins_idealO : Coins (idealO o sec) := by
  intro k s
  rw [idealO_run_inl, ownedRomImpl_run_inl, Functor.map_map]

variable (p : OracleComp (spec I J Sct) α) (a b : OCache)

noncomputable abbrev realRun :=
  (simulateQ (pair (realW w n) (realO o sec)) p).run (initW a, b, fun _ => none)

noncomputable abbrev idealRun :=
  (simulateQ (pair (idealW w n) (idealO o sec)) p).run
    (initW a, (b, ∅), fun _ => none, false)

/-- Move the *event* twice, leaving both bad events in the final ideal game.
No probability or count in the intermediate game is charged. -/
theorem prEvent_real_le_or (hw : PtInj w n)
    (ho : ∀ i j s t, o i s = o j t → i = j)
    (P : α × WState I × OCache × OMarks J → Prop) :
    Pr{let z ← realRun w n o sec p a b}[P z] ≤
    Pr{let z ← idealRun w n o sec p a b}[
      (P (z.1, mergeW w n z.2.1, mergeO o sec z.2.2) ∨ BadW w n z.2.1) ∨ BadO o sec z.2.2] := by
  let mid := (simulateQ (pair (idealW w n) (realO o sec)) p).run (initW a, b, fun _ => none)
  apply le_trans (b := Pr{let z ← mid}[P (z.1, mergeW w n z.2.1, z.2.2) ∨ BadW w n z.2.1])
  · unfold realRun mid
    rw [run_left p (coins_realW w n), run_left p (coins_idealW w n), prEvent_map, prEvent_map]
    exact prEvent_realW_le_or hw ((simulateQ (keepLeft _ (realO o sec)) p).run (b, fun _ => none)) a
      (fun z => P (z.1.1, z.2, z.1.2))
  · unfold mid idealRun
    rw [run_right p (coins_realO o sec), run_right p (coins_idealO o sec),
      prEvent_map, prEvent_map]
    have h := (dominatedO o sec ho).prEvent_simulateQ_run_le_map_or_bad
      (preservesInv_invO o sec ho) (preservesInv_badO o sec)
      ((simulateQ (keepRight _ (idealW w n)) p).run (initW a))
      ((b, ∅), fun _ => none, false) (invO_init o sec b)
      (fun z => P (z.1.1, mergeW w n z.1.2, z.2) ∨ BadW w n z.1.2)
    rwa [mergeO_init] at h

variable {w n o} {ε : ℝ≥0∞}

noncomputable def count (shape : Security.Compression.Query → Bool) (c : OCache) : ℝ≥0∞ :=
  ↑(c.log.countP fun e => shape e.2)

theorem badWalk_le (hw : PtInj w n)
    (hε : ∀ (i : I × ℕ) (x : Security.Compression.Query),
      Pr{let u ← ($ᵗ Vector UInt32 8 : ProbComp _)}[x = .blake2s (w i.1 i.2 u)] ≤ ε)
    (shape : Security.Compression.Query → Bool)
    (hshape : ∀ (i : I × ℕ) u, shape (.blake2s (w i.1 i.2 u)) = true)
    (ha : a.Covered) :
    Pr{let z ← idealRun w n o sec p a b}[BadW w n z.2.1] ≤
      ε * ∑' z, Pr{let y ← idealRun w n o sec p a b}[y = z] * count shape z.2.1.1.1 := by
  unfold idealRun
  rw [run_left p (coins_idealW w n), prEvent_map, tsum_prEvent_map_mul]
  exact prEvent_badW_ideal_le hw hε shape hshape _ a ha

variable [SampleableType Sct] [Fintype J] [SampleableType (J → Sct)]

theorem badOpen_le (ho : ∀ i j s t, o i s = o j t → i = j)
    (hε : ∀ i (x : Security.Compression.Query),
      Pr{let u ← ($ᵗ Sct : ProbComp _)}[x = .blake2s (o i u)] ≤ ε)
    (shape : Security.Compression.Query → Bool)
    (hshape : ∀ i u, shape (.blake2s (o i u)) = true)
    (hb : b.Covered) :
    Pr{let s ← ($ᵗ (J → Sct) : ProbComp _); let z ← idealRun w n o s p a b}[BadO o s z.2.2] ≤
      ε * ∑' z, Pr{let y ← ($ᵗ (J → Sct) : ProbComp _) >>= fun s => idealRun w n o s p a b}[y = z] * count shape z.2.2.1.1 := by
  let oa := (simulateQ (keepRight _ (idealW w n)) p).run (initW a)
  have h : Pr{let s ← ($ᵗ (J → Sct) : ProbComp _); let z ← (simulateQ (idealO o s) oa).run (initD (I := J) (Sct := Sct) b).1}[BadO o s z.2] ≤
      ε * ∑' z, Pr{let y ← ($ᵗ (J → Sct) : ProbComp _) >>= fun s => (simulateQ (idealO o s) oa).run (initD (I := J) (Sct := Sct) b).1}[y = z] *
          count shape z.2.1.1 := by
    have he := prEvent_idealO_eq_deferO o oa (initD (I := J) (Sct := Sct) b).1
      fun z => BadO o z.2.2 z.2.1
    rw [he]
    unfold count
    rw [tsum_idealO_eq_deferO o oa _ fun l => ((l.countP fun e => shape e.2 : ℕ) : ℝ≥0∞)]
    exact prEvent_badO_defer_le ho hε shape hshape oa b hb
  unfold idealRun
  simp only [run_right p (coins_idealO o _), ← map_bind, tsum_prEvent_map_mul]
  simp only [Functor.map_map]
  exact h

/-- One adaptive run, one budget. The event can inspect the secret table, the output,
and both real states. Its image under the two merges must imply one of the bad events. -/
theorem real_le_budget (hw : PtInj w n) (ho : ∀ i j s t, o i s = o j t → i = j)
    (hεw : ∀ (i : I × ℕ) (x : Security.Compression.Query),
      Pr{let u ← ($ᵗ Vector UInt32 8 : ProbComp _)}[x = .blake2s (w i.1 i.2 u)] ≤ ε)
    (hεo : ∀ i (x : Security.Compression.Query),
      Pr{let u ← ($ᵗ Sct : ProbComp _)}[x = .blake2s (o i u)] ≤ ε)
    (cw co : Security.Compression.Query → Bool)
    (hcw : ∀ (i : I × ℕ) u, cw (.blake2s (w i.1 i.2 u)) = true)
    (hco : ∀ i u, co (.blake2s (o i u)) = true)
    (ha : a.Covered) (hb : b.Covered)
    (P : (J → Sct) → α × WState I × OCache × OMarks J → Prop)
    (hP : ∀ s, ∀ z ∈ support (idealRun w n o s p a b),
      P s (z.1, mergeW w n z.2.1, mergeO o s z.2.2) → BadW w n z.2.1 ∨ BadO o s z.2.2)
    {q : ℕ} (hq : ∀ s, ∀ z ∈ support (idealRun w n o s p a b),
      count cw z.2.1.1.1 + count co z.2.2.1.1 ≤ q) :
    Pr{let s ← ($ᵗ (J → Sct) : ProbComp _); let z ← realRun w n o s p a b}[P s z] ≤ ε * q := by
  let X := fun s => idealRun w n o s p a b
  let U : ProbComp (J → Sct) := $ᵗ (J → Sct)
  have hW : Pr{let s ← U; let z ← X s}[BadW w n z.2.1] ≤
      ε * ∑' z, Pr{let y ← U >>= X}[y = z] * count cw z.2.1.1.1 := by
    rw [tsum_prEvent_bind_mul, ← ENNReal.tsum_mul_left]
    rw [← map_bind, prEvent_bind_eq_tsum]
    refine tsum_le_tsum fun s => ?_
    rw [mul_left_comm ε]
    exact mul_le_mul_right (badWalk_le (o := o) s p a b hw hεw cw hcw ha) _
  have hO := badOpen_le (w := w) (n := n) p a b ho hεo co hco hb
  refine (prEvent_bind_le_add_of_forall_le' U (fun s => realRun w n o s p a b) X X P
    (fun _ z => BadW w n z.2.1) (fun s z => BadO o s z.2.2) fun s => ?_).trans ?_
  · refine (prEvent_real_le_or w n o s p a b hw ho (P s)).trans ?_
    refine (prEvent_mono_of_support _ _ _ fun z hz he => ?_).trans
      (prEvent_or_le (X s) (fun z => BadW w n z.2.1) (fun z => BadO o s z.2.2))
    rcases he with (he | he) | he
    · exact hP s z hz he
    · exact .inl he
    · exact .inr he
  · refine (add_le_add hW hO).trans ?_
    rw [← mul_add, ← tsum_add]
    change ε * (∑' z, (Pr{let y ← U >>= X}[y = z] * count cw z.2.1.1.1 +
      Pr{let y ← U >>= X}[y = z] * count co z.2.2.1.1)) ≤ _
    simp only [← mul_add]
    refine mul_le_mul_right (tsum_prEvent_mul_le_of_forall_mem_support (U >>= X)
      (f := fun z => count cw z.2.1.1.1 + count co z.2.2.1.1) (c := q) fun z hz => ?_) _
    obtain ⟨s, _, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    exact hq s z hz

end Hidden

end BonsaiProof.Compression.Joint
