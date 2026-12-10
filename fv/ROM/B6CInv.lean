import ROM.B6CCouple
import ROM.B6CDecode

/-!
# B6-C: the invariant of the eager game, and the bad event

The invariant of the states of the eager game `progE` under which it dominates the compression
experiment until the bad event (`ROM/B6CGames.lean`), and the facts about the bad event that do
not depend on the step.

Plan: `fv/plans/stretch-b6.md` (in Lean: the proof of the simulation bound).

- `chainOf p`: the chain of the blocks of a BLAKE2b point before its last block.
- `InvE S`: the presampled first blocks are `firstBlocks S` with distinct values; every known
  chain of the simulator is a chain of the table; the table has the chaining value of a chain
  only after that of its prefix, and the answer at a BLAKE2b point only after the chaining value
  before its last block; and the BLAKE2s answer at a message completed after a presampled block
  is in the table exactly when the simulator's own answer at its final compression is.
- `invE_init`: the invariant holds at the start, for distinct presampled values.
- `isCV_mono`, `bad_mono`, `le_of_mem_support_sem`, `preservesInv_bad`: the table of a step of
  `sem` only grows, and so the bad event, once it holds, holds to the end of the run.
- `DomE S`: **the domination of the compression experiment by the eager game**, as a statement:
  from a state of the invariant without the bad event, a step of the eager game, read through
  `viewR` and restricted to a final table without the bad event, puts on every event at most the
  mass of the step of the compression experiment from the table that `viewR` reads.
-/

open OracleSpec OracleComp ENNReal

namespace ROM.B6C

open Surface Surface.Spec Surface.Blake2 Surface.Compression

/-- The chain of the blocks of a BLAKE2b point before its last block, with the key length. -/
def chainOf (p : Point) : ChainPt :=
  ((keyMsg p).1.size, (blocks (keyMsg p).1 (keyMsg p).2 : List (Vector UInt64 16)).dropLast)

/-- The compression table that a state of the eager game stands for. -/
noncomputable def viewE (s : GState) : compSpec.QueryCache := viewR s.1.1.pre s.2

/-- The bad event of a state of the eager game: of its table. -/
def BadE (S : Node) (s : GState) : Prop := Bad S s.2

/-- **The invariant of the eager game** for the public seed `S`. -/
structure InvE (S : Node) (s : GState) : Prop where
  /-- The presampled first blocks are those of `firstBlocks S`. -/
  pre_fst : s.1.1.pre.map Prod.fst = firstBlocks S
  /-- The presampled values are distinct. -/
  pre_snd : (s.1.1.pre.map Prod.snd).Nodup
  /-- A known chain of the simulator is a chain of the table. -/
  chains : ∀ h ch, s.1.1.chains h = some ch → IsCV s.2 ch h
  /-- The table has the chaining value of a chain only after that of its prefix. -/
  mid : ∀ ch v, s.2 (midPt ch) = some v → ch.2 ≠ [] ∧ ∃ u, IsCV s.2 (ch.1, ch.2.dropLast) u
  /-- The table has the answer at a BLAKE2b point only after the chaining value before its last
  block. -/
  fin : ∀ p, (∀ m, p ≠ .blake2s m) → s.2 (.inl p) ≠ none → ∃ u, IsCV s.2 (chainOf p) u
  /-- The BLAKE2s answer at a message completed after a presampled block is in the table exactly
  when the simulator's own answer at its final compression is. -/
  pair : ∀ msg b m₂ h, (blocks #[] msg : List (Vector UInt32 16)) = [b, m₂] →
    s.1.1.pre.lookup b = some h →
    (s.2 (.inl (.blake2s msg)) = none ↔
      s.2 (ownPt (.blake2s ⟨h, m₂, counter msg.size, true⟩)) = none)

/-- The presampled first blocks of `coreOf S vals` are those of `firstBlocks S`. -/
theorem coreOf_pre_fst (S : Node) {vals : List (Vector UInt32 8)}
    (hv : vals.length = (firstBlocks S).length) :
    (coreOf S vals).pre.map Prod.fst = firstBlocks S := by
  simp [coreOf, List.map_fst_zip, hv]

/-- **The invariant at the start.** For distinct presampled values, the start state of the eager
game satisfies the invariant. -/
theorem invE_init (S : Node) {vals : List (Vector UInt32 8)}
    (hv : vals.length = (firstBlocks S).length) (hn : vals.Nodup) :
    InvE S ((coreOf S vals, []), ∅) where
  pre_fst := coreOf_pre_fst S hv
  pre_snd := by simpa [coreOf, List.map_snd_zip, hv] using hn
  chains h ch hc := by
    simp only [coreOf, chains₀] at hc
    left
    split_ifs at hc with h0 h20 h40 <;> cases hc
    · exact ⟨rfl, Or.inl rfl, h0⟩
    · exact ⟨rfl, Or.inr (Or.inl rfl), h20⟩
    · exact ⟨rfl, Or.inr (Or.inr rfl), h40⟩
  mid ch v hc := by simp at hc
  fin p _ hc := by simp at hc
  pair msg b m₂ h _ _ := by simp

/-! ## The table only grows -/

/-- A chain of a table is a chain of every larger table. -/
theorem isCV_mono {c c' : tapeSpec.QueryCache} (hc : c ≤ c') {ch : ChainPt}
    {v : Vector UInt64 8} (h : IsCV c ch v) : IsCV c' ch v := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (hc h)

/-- The bad event of a table holds for every larger table. -/
theorem bad_mono {S : Node} {c c' : tapeSpec.QueryCache} (hc : c ≤ c') (h : Bad S c) :
    Bad S c' := by
  rcases h with ⟨ch₁, ch₂, v, hne, h₁, h₂⟩ | ⟨x, ch, hx, hcv, hs⟩ | ⟨msg, hm, hg⟩
  · exact Or.inl ⟨ch₁, ch₂, v, hne, isCV_mono hc h₁, isCV_mono hc h₂⟩
  · refine Or.inr (Or.inl ⟨x, ch, ?_, isCV_mono hc hcv, hs⟩)
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hx
    rw [hc hy]
    exact Option.some_ne_none y
  · refine Or.inr (Or.inr ⟨msg, ?_, hg⟩)
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hm
    rw [hc hy]
    exact Option.some_ne_none y

/-- A step of `sem` only adds entries to the table. -/
theorem le_of_mem_support_sem {σ : Type}
    (h : QueryImpl (Oracle.hashSpec + compSpec) (StateT σ (OracleComp tapeSpec)))
    (t : xSpec.Domain) (s : σ × tapeSpec.QueryCache) {z : xSpec.Range t × (σ × tapeSpec.QueryCache)}
    (hz : z ∈ support ((sem h t).run s)) : s.2 ≤ z.2.2 := by
  rcases t with n | t
  · rw [sem_inl_run] at hz
    simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact le_rfl
  · rw [sem_inr_run] at hz
    simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    exact QueryImpl.le_snd_of_mem_support_run_simulateQ_withCaching (z := r) uniformSampleImpl _
      hr

/-- **The bad event is preserved** by every step of `sem`. -/
theorem preservesInv_bad (S : Node) {σ : Type}
    (h : QueryImpl (Oracle.hashSpec + compSpec) (StateT σ (OracleComp tapeSpec))) :
    QueryImpl.PreservesInv (sem h) (fun s => Bad S s.2) :=
  fun t s hs _ hz => bad_mono (le_of_mem_support_sem h t s hz) hs

/-! ## The domination, as a statement -/

/-- **The domination of the compression experiment by the eager game** until the bad event, for
the public seed `S`: VCVio's `QueryImpl.DominatedUntilBad` for the eager game, the compression
experiment, the map `viewE`, the invariant `InvE S` and the bad event `BadE S`. -/
def DomE (S : Node) : Prop :=
  QueryImpl.DominatedUntilBad (sem progE) implR viewE (InvE S) (BadE S)

end ROM.B6C
