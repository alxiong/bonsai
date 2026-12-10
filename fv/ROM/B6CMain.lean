import ROM.B6CInv
import ROM.B6CEndR
import ROM.B6CTransfer

/-!
# B6-C: the simulation bound from its parts

The simulation bound `Simulates` from the parts of its proof: the domination of the compression
experiment by the eager game (`DomE`), the invariant of the eager game, the bound on the bad
event of the eager game (`BadBound`), the weighted budget of the experiment of the proof
(`ChargeBound`), and the end of the coupling at the simulated adversary (`EndI`).

Plan: `fv/plans/stretch-b6.md` (in Lean: the proof of the simulation bound).

- `prEvent_bind_le_split`, `prEvent_bind_le_const_add'`: an event after a first stage, bounded
  stage by stage.
- `BadBound`, `ChargeBound`, `EndI`: three of the parts, as statements.
- `prEvent_run_implR_le`: for distinct presampled values, the compression experiment of the
  proof wins at most as often as the experiment of the simulated adversary, plus the probability
  of the bad event in the eager game.
- `simulates_of`: **the simulation bound from its parts.**
-/

open OracleSpec OracleComp ENNReal

namespace ROM.B6C

open Surface Surface.Spec Surface.Blake2 Surface.Compression

/-! ## Events after a first stage -/

/-- An event after a first stage is at most the probability that the first stage misses `P`,
plus the event after the first stage and another continuation, plus `T`, if the two
continuations differ by at most `T` wherever the first stage satisfies `P`. -/
theorem prEvent_bind_le_split {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β)
    (q : β → Prop) (P : α → Prop) (T : ℝ≥0∞)
    (h : ∀ a, P a → Pr{let y ← f a}[q y] ≤ Pr{let y ← g a}[q y] + T) :
    Pr{let y ← mx >>= f}[q y] ≤ Pr{let a ← mx}[¬ P a] + (Pr{let y ← mx >>= g}[q y] + T) := by
  classical
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, prEvent_eq_tsum_ite]
  have hT : ∑' a, Pr{let z ← mx}[z = a] * T ≤ T := by
    rw [ENNReal.tsum_mul_right]
    exact (mul_le_mul_left (tsum_prEvent_le_one mx) T).trans (one_mul T).le
  refine le_trans ?_ (add_le_add le_rfl (add_le_add le_rfl hT))
  rw [← tsum_add, ← tsum_add]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : P a
  · simp only [ha, not_true_eq_false, ite_false, zero_add]
    rw [← mul_add]
    exact mul_le_mul_right (h a ha) _
  · simp only [ha, not_false_eq_true, ite_true]
    refine le_trans ?_ (le_add_right le_rfl)
    exact (mul_le_mul_right (prEvent_le_one _) _).trans (mul_one _).le

/-- An event after a first stage is at most `C` plus the event after the first stage and
another continuation, if the two continuations differ by at most `C` everywhere. -/
theorem prEvent_bind_le_const_add' {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β)
    (q : β → Prop) (C : ℝ≥0∞) (h : ∀ a, Pr{let y ← f a}[q y] ≤ C + Pr{let y ← g a}[q y]) :
    Pr{let y ← mx >>= f}[q y] ≤ C + Pr{let y ← mx >>= g}[q y] := by
  have := prEvent_bind_le_split mx f g q (fun _ => True) C fun a _ => by
    rw [add_comm]; exact h a
  simpa [add_comm] using this

/-! ## The parts, as statements -/

/-- **The bound on the bad event of the eager game.** For a computation of the experiment's
oracles with weighted budget `N` whose honest BLAKE2s points are calls of F, H or G of the key
with public seed `S`, the bad event of the eager game, from the presampled values `vals`, has
probability at most `(N² + 2N) / 2^512`. -/
def BadBound : Prop :=
  ∀ {α : Type} (oa : OracleComp xSpec α) (S : Node) (vals : List (Vector UInt32 8)) (N : ℕ),
    vals.length = (firstBlocks S).length → PFunctor.FreeM.IsChargeBound oa wtX N →
    AllQueriesSatisfy oa (GoodX S) →
    Pr{let z ← (simulateQ (sem progE) oa).run ((coreOf S vals, []), ∅)}[Bad S z.2.2] ≤
      ((N ^ 2 + 2 * N : ℕ) : ℝ≥0∞) / 2 ^ 512

/-- **The budget of the experiment of the proof.** For an adversary of cost `q` with `qs`
signing queries, the experiment has weighted budget `q_b = q + 2^96 qs + 2^64`, and its honest
BLAKE2s points are calls of F, H or G of the key. -/
def ChargeBound : Prop :=
  ∀ (mode : Mode) (A : Compression.Adversary) (q qs : ℕ), A.QueryBound q qs →
    ∀ (K : Vector UInt8 40) (S : Node),
      PFunctor.FreeM.IsChargeBound (xExp mode A K S) wtX (blake2bBudget q qs) ∧
        AllQueriesSatisfy (xExp mode A K S) (GoodX S)

/-- **The end of the coupling at the simulated adversary.** The advantage of the simulated
adversary is the probability that the experiment of the proof wins in the experiment of the
simulated adversary, from the presampled values. -/
def EndI : Prop :=
  ∀ (mode : Mode) (A : Compression.Adversary),
    Games.advantage mode (simAdversary A) = Pr{let win ← (do
      let K ← $ᵗ Vector UInt8 40
      let S ← $ᵗ Node
      let vals ← sampleList (Vector UInt32 8) (firstBlocks S).length
      (simulateQ (sem progI) (xExp mode A K S)).run' (coreOf S vals, ∅) :
        ProbComp Bool)}[win = true]

/-! ## The assembly -/

/-- **One key, distinct presampled values.** The experiment of the proof, run as the compression
experiment from the presampled table, wins at most as often as in the experiment of the
simulated adversary, plus the probability of the bad event in the eager game. -/
theorem prEvent_run_implR_le {S : Node} (hDom : DomE S)
    (hInv : QueryImpl.PreservesInv (sem progE) (InvE S)) {α : Type} (oa : OracleComp xSpec α)
    {vals : List (Vector UInt32 8)} (hv : vals.length = (firstBlocks S).length)
    (hn : vals.Nodup) (P : α → Prop) :
    Pr{let z ← (simulateQ implR oa).run (viewR (coreOf S vals).pre ∅)}[P z.1] ≤
      Pr{let z ← (simulateQ (sem progI) oa).run (coreOf S vals, ∅)}[P z.1] +
        Pr{let z ← (simulateQ (sem progE) oa).run ((coreOf S vals, []), ∅)}[Bad S z.2.2] := by
  have h := hDom.prEvent_simulateQ_run_le_map_or_bad hInv (preservesInv_bad S progE) oa
    ((coreOf S vals, []), ∅) (invE_init S hv hn) (fun z => P z.1)
  exact h.trans (prEvent_progE_or_le oa _ ∅ P (Bad S))

/-- **The simulation bound from its parts.** -/
theorem simulates_of (hDom : ∀ S, DomE S)
    (hInv : ∀ S, QueryImpl.PreservesInv (sem progE) (InvE S)) (hBad : BadBound)
    (hCh : ChargeBound) (hI : EndI) (mode : Mode) : Simulates mode := by
  intro A q qs _ hA
  rw [advantage_eq_implR, hI]
  set C : ℝ≥0∞ := ((digitBlockCount + 1).choose 2 : ℕ) / 2 ^ 256
  set T : ℝ≥0∞ := ((blake2bBudget q qs ^ 2 + 2 * blake2bBudget q qs : ℕ) : ℝ≥0∞) / 2 ^ 512
  have hloss : lossC q qs = C + T := rfl
  rw [hloss, add_comm]
  refine prEvent_bind_le_const_add' _ _ _ _ _ fun K => ?_
  refine prEvent_bind_le_const_add' _ _ _ _ _ fun S => ?_
  have hsplit := prEvent_bind_le_split (sampleList (Vector UInt32 8) (firstBlocks S).length)
    (fun vals => (simulateQ implR (xExp mode A K S)).run' (viewR (coreOf S vals).pre ∅))
    (fun vals => (simulateQ (sem progI) (xExp mode A K S)).run' (coreOf S vals, ∅))
    (fun w => w = true) (fun vals => vals.Nodup ∧ vals.length = (firstBlocks S).length) T
    fun vals ⟨hn, hv⟩ => by
      simp only [StateT.run'_eq, prEvent_map]
      obtain ⟨hc, hg⟩ := hCh mode A q qs hA K S
      exact (prEvent_run_implR_le (hDom S) (hInv S) _ hv hn (· = true)).trans
        (add_le_add le_rfl (hBad _ S vals _ hv hc hg))
  have hcoll : Pr{let a ← sampleList (Vector UInt32 8) (firstBlocks S).length}[
      ¬ (a.Nodup ∧ a.length = (firstBlocks S).length)] ≤ C := by
    refine le_trans (prEvent_mono_of_support _ _ (fun a : List (Vector UInt32 8) => ¬ a.Nodup)
      fun a ha h hn => h ⟨hn, length_of_mem_support_sampleList _ ha⟩) ?_
    exact prEvent_firstBlocks_collision_le S
  calc _ ≤ _ := hsplit
    _ ≤ C + (_ + T) := add_le_add hcoll le_rfl
    _ = C + T + _ := by ring

end ROM.B6C
