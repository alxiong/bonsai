import ROM.B6CGames

/-!
# B6-C: uniform chaining values and their bytes

Three facts about uniform sampling and the bytes of the chaining values of BLAKE2, used where the
simulator completes a 20-byte answer of BLAKE2s and where a chaining value of BLAKE2b is drawn as
bytes.

Plan: `fv/plans/stretch-b6.md` (in Lean: the proof of the simulation bound).

- `first20s_completeS`: the first 20 digest bytes of a completed BLAKE2s answer are the answer.
- `wordsOf_bytes_evalDistEq`: the words of 64 uniform bytes are a uniform chaining value of
  BLAKE2b.
- `completeS_evalDistEq`: a uniform answer of BLAKE2s, completed with the last 12 digest bytes of
  an independent uniform chaining value, is a uniform chaining value together with its first 20
  digest bytes.
-/

open OracleSpec OracleComp ENNReal

namespace ROM.B6C

open Surface Surface.Spec Surface.Blake2 Surface.Compression
open Surface.Blake2.Word (w ofNat toUInt8 wordLE)

section E

/-- An injection between finite types of equal size is a bijection. -/
private theorem bijective_of_card {α β : Type} [Finite β] {f : α → β}
    (hf : Function.Injective f) (hc : Nat.card α = Nat.card β) : Function.Bijective f :=
  hf.bijective_of_nat_card_le hc.ge

/-- The first 20 and the last 12 digest bytes of a BLAKE2s chaining value. -/
def splitS (u : Vector UInt32 8) : Node × Vector UInt8 12 :=
  (first20s u, Vector.ofFn fun i : Fin 12 => (digest 32 u)[20 + i.val])

/-- The BLAKE2s chaining value whose digest is the 20 bytes of a node followed by 12 bytes. -/
def joinS (p : Node × Vector UInt8 12) : Vector UInt32 8 :=
  wordsOf UInt32 (p.1.toArray ++ p.2.toArray)

/-- The first part of the split is the first 20 digest bytes. -/
theorem splitS_fst (u : Vector UInt32 8) : (splitS u).1 = first20s u := rfl

/-- The second part of the split is the last 12 digest bytes. -/
theorem splitS_snd (u : Vector UInt32 8) :
    (splitS u).2 = Vector.ofFn fun i : Fin 12 => (digest 32 u)[20 + i.val] := rfl

/-- Splitting the chaining value of 32 bytes gives back the bytes. -/
theorem splitS_joinS (p : Node × Vector UInt8 12) : splitS (joinS p) = p := by
  obtain ⟨r, c⟩ := p
  have h := digest_wordsOf (W := UInt32) (nn := 32) (by decide)
    ⟨r.toArray ++ c.toArray, by simp⟩
  have hd : ∀ i (hi : i < 32), (digest 32 (joinS (r, c)))[i] =
      (r.toArray ++ c.toArray)[i]'(by simpa using hi) := fun i hi => by
    have := congrArg (fun v : Vector UInt8 32 => v[i]) h
    simpa [joinS] using this
  refine Prod.ext (Vector.ext fun i hi => ?_) (Vector.ext fun i hi => ?_)
  · rw [splitS_fst]
    simp only [first20s, Vector.getElem_ofFn, Fin.getElem_fin]
    rw [hd i (by omega)]
    simp [Array.getElem_append_left (show i < r.toArray.size by simpa using hi)]
  · rw [splitS_snd]
    simp only [Vector.getElem_ofFn]
    rw [hd (20 + i) (by omega), Array.getElem_append_right (by simp)]
    simp

/-- `joinS` is injective: `splitS` undoes it. -/
theorem joinS_injective : Function.Injective joinS :=
  Function.LeftInverse.injective splitS_joinS

/-- `joinS` is a bijection: it is injective, and both types have `2^256` elements. -/
theorem joinS_bijective : Function.Bijective joinS := by
  refine bijective_of_card joinS_injective ?_
  rw [Nat.card_prod, Nat.card_arrayVector, Nat.card_arrayVector, Nat.card_arrayVector]
  have h8 : Nat.card UInt8 = 2 ^ 8 := by
    rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8]
  have h32 : Nat.card UInt32 = 2 ^ 32 := by
    rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt32]
  rw [h8, h32]
  norm_num

/-- Joining the split of a chaining value gives back the chaining value. -/
theorem joinS_splitS (u : Vector UInt32 8) : joinS (splitS u) = u := by
  obtain ⟨p, rfl⟩ := joinS_bijective.2 u
  rw [splitS_joinS]

/-- `completeS r v` joins `r` with the last 12 digest bytes of `v`. -/
theorem completeS_eq_joinS (r : Node) (v : Vector UInt32 8) :
    completeS r v = joinS (r, (splitS v).2) := by
  have h : (digest 32 v).toArray.extract 20 32 = (splitS v).2.toArray := by
    rw [splitS_snd]
    ext i hi hi'
    · simp
    · simp [Array.getElem_extract]
  rw [completeS, h]
  rfl

/-- The first 20 digest bytes of `joinS (r, c)` are `r`. -/
theorem first20s_joinS (r : Node) (c : Vector UInt8 12) : first20s (joinS (r, c)) = r := by
  rw [← splitS_fst, splitS_joinS]

/-- The first 20 digest bytes of `completeS r v` are `r`. -/
theorem first20s_completeS (r : Node) (v : Vector UInt32 8) : first20s (completeS r v) = r := by
  rw [completeS_eq_joinS, first20s_joinS]

/-- The words of 64 uniform bytes are a uniform chaining value of BLAKE2b: the digest of the words
of 64 bytes is those bytes, so the map is injective, and both types have `2^512` elements. -/
theorem wordsOf_bytes_evalDistEq :
    ((fun r : Vector UInt8 64 => wordsOf UInt64 r.toArray) <$> ($ᵗ Vector UInt8 64) :
      ProbComp (Vector UInt64 8)) =ᵈ ($ᵗ Vector UInt64 8 : ProbComp (Vector UInt64 8)) := by
  refine SampleableType.map_uniformSample_evalDistEq_of_bijective (bijective_of_card ?_ ?_)
  · exact Function.LeftInverse.injective (g := digest 64)
      fun r => digest_wordsOf (W := UInt64) (by decide) r
  · rw [Nat.card_arrayVector, Nat.card_arrayVector]
    have h8 : Nat.card UInt8 = 2 ^ 8 := by
      rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8]
    have h64 : Nat.card UInt64 = 2 ^ 64 := by
      rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt64]
    rw [h8, h64]
    norm_num

/-- A uniform chaining value of BLAKE2s is `joinS` of independent uniform first 20 and last 12
digest bytes. -/
private theorem uniform_eq_joinS :
    ($ᵗ Vector UInt32 8 : ProbComp (Vector UInt32 8)) =ᵈ
      (do let r ← $ᵗ Node; let c ← $ᵗ Vector UInt8 12; pure (joinS (r, c)) :
        ProbComp (Vector UInt32 8)) :=
  (SampleableType.evalDistEq_uniformSample_pair_of_bijective (f := fun r c => joinS (r, c))
    (by simpa [Function.uncurry_def] using joinS_bijective)).symm

/-- **A completed BLAKE2s answer is uniform.** A uniform node `r`, with the chaining value that
completes it with the last 12 digest bytes of an independent uniform chaining value, is
distributed as the first 20 digest bytes of a uniform chaining value, with that chaining value. -/
theorem completeS_evalDistEq :
    ((do
      let r ← $ᵗ Node
      let v ← $ᵗ Vector UInt32 8
      pure (r, completeS r v)) : ProbComp (Node × Vector UInt32 8)) =ᵈ
    ((do
      let u ← $ᵗ Vector UInt32 8
      pure (first20s u, u)) : ProbComp (Node × Vector UInt32 8)) := by
  calc ((do
      let r ← $ᵗ Node
      let v ← $ᵗ Vector UInt32 8
      pure (r, completeS r v)) : ProbComp (Node × Vector UInt32 8))
      =ᵈ ((do
        let r ← $ᵗ Node
        let _ ← $ᵗ Node
        let c ← $ᵗ Vector UInt8 12
        pure (r, joinS (r, c))) : ProbComp (Node × Vector UInt32 8)) := by
        refine EvalDistEq.bind_right _ fun r => ?_
        simp only [completeS_eq_joinS]
        refine (uniform_eq_joinS.bind_left _).trans ?_
        simp only [bind_assoc, pure_bind, splitS_joinS]
        exact .rfl
    _ =ᵈ ((do
        let r ← $ᵗ Node
        let c ← $ᵗ Vector UInt8 12
        pure (r, joinS (r, c))) : ProbComp (Node × Vector UInt32 8)) :=
        EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_const _ _
    _ =ᵈ ((do
        let u ← $ᵗ Vector UInt32 8
        pure (first20s u, u)) : ProbComp (Node × Vector UInt32 8)) := by
        refine EvalDistEq.trans ?_ (uniform_eq_joinS.bind_left _).symm
        simp only [bind_assoc, pure_bind]
        refine EvalDistEq.bind_right _ fun r => EvalDistEq.bind_right _ fun c => ?_
        rw [first20s_joinS]

end E

end ROM.B6C
