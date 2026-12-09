import ROM.B6CBlocks
import ROM.ProbLemmas
import VCVio.OracleComp.Constructions.SampleableType.Measure
import Bonsai.Positions
import Bonsai.Enc

/-!
# B6-C: the first blocks of the digit hash

RB-B6: the first blocks of the digit hash G that key generation, signing and verification evaluate
form a set `digitBlocks S` that the public seed fixes, of at most `2^48 + 2^40 + 2^32` blocks, and
`N` independent uniform 256-bit chaining values collide with probability at most `C(N, 2) / 2^256`.
For the chaining values of `digitBlocks S` this is below `2^-160`, whatever the number of queries:
the loss of G in the compression model.

Plan: `fv/plans/stretch-b6.md` (the digit hash G).

- `digitPrefix`, `digitRest`: the first 64 bytes of the input of G (digit label, `S`, address,
  the first two bytes of the signed node) and the last 22 (the rest of the node, the counter).
- `digitBlocks S`: the first blocks of G at the positions of the hypertree, for every two-byte
  prefix of the node, as a list: layer 0 with a tree below `2^24` and a leaf below `2^8`, layer 1
  with a tree below `2^16` and a leaf below `2^8`, layer 2 with tree 0 and a leaf below `2^16`.
- `length_digitBlocks`: there are `2^48 + 2^40 + 2^32` of them, counted with repetition.
- `digitPrefix_mem`: the first block of G at a position of a path (`pathPos`) is one of them.
- `sampleList`, `prEvent_not_nodup_sampleList_le`: `n` independent uniform samples are not
  distinct with probability at most `C(n, 2)` times the largest point probability (birthday).
- `prEvent_chainCollision_le`, `prEvent_digitCollision_le`: the chaining values of the distinct
  blocks of `digitBlocks S`, sampled before the adversary runs, collide with probability at most
  `C(N_S, 2) / 2^256 ≤ 2^-160`.
-/

open OracleSpec OracleComp ENNReal

namespace ROM.B6C

open Surface.Spec Surface.Blake2 Bonsai Bonsai.Enc

/-! ## The input of G -/

/-- The first 64 bytes of the input of G: the digit label, `S`, the address and the first two
bytes of the signed node `V`. -/
def digitPrefix (S : Node) (A : Address) (V : Node) : Bytes :=
  digitLabel ++ S.toArray ++ A.encode ++ V.toArray.extract 0 2

/-- The last 22 bytes of the input of G: the other 18 bytes of `V` and the counter. -/
def digitRest (V : Node) (c : UInt32) : Bytes := V.toArray.extract 2 20 ++ be32 c

@[simp] theorem digitPrefix_size (S : Node) (A : Address) (V : Node) :
    (digitPrefix S A V).size = 64 := by
  simp [digitPrefix]

@[simp] theorem digitRest_size (V : Node) (c : UInt32) : (digitRest V c).size = 22 := by
  simp [digitRest, be32]

/-- The input of G is its prefix and its rest. -/
theorem digitInput_eq (S : Node) (A : Address) (V : Node) (c : UInt32) :
    digitLabel ++ S.toArray ++ A.encode ++ V.toArray ++ be32 c =
      digitPrefix S A V ++ digitRest V c := by
  have hV : V.toArray = V.toArray.extract 0 2 ++ V.toArray.extract 2 20 := by
    rw [Array.extract_append_extract]
    apply Array.ext (by simp)
    intro i h₁ h₂
    simp
  conv_lhs => rw [hV]
  simp only [digitPrefix, digitRest, Array.append_assoc]

/-! ## The set of first blocks -/

/-- The number of tree bits at a layer: 24, 16 and 0 from the bottom. -/
def treeBits : Fin 3 → ℕ
  | 0 => 24
  | 1 => 16
  | 2 => 0

/-- The first block of G for the public seed `S` at the position `p`, with the two bytes `v₀`, `v₁`
of the signed node. -/
def digitBlockAt (S : Node) (p : Position) (v₀ v₁ : UInt8) : Vector UInt32 16 :=
  block (digitLabel ++ S.toArray ++ p.digitHash.encode ++ #[v₀, v₁]) 0

/-- The positions of layer `ℓ`: a tree below `2 ^ treeBits ℓ` and a leaf below `2 ^ height ℓ`. -/
def positionsAt (ℓ : Fin 3) : List Position :=
  (List.range (2 ^ treeBits ℓ)).flatMap fun t =>
    (List.range (2 ^ height ℓ)).map fun l => ⟨ℓ, t.toUInt32, l.toUInt32⟩

/-- `B_S`: the first blocks of G for the public seed `S` at the positions of the hypertree, for
every two bytes of the signed node, as a list. -/
def digitBlocks (S : Node) : List (Vector UInt32 16) :=
  (List.finRange 3).flatMap fun ℓ => (positionsAt ℓ).flatMap fun p =>
    (List.range 256).flatMap fun a => (List.range 256).map fun b =>
      digitBlockAt S p a.toUInt8 b.toUInt8

/-- `N_S`: the number of first blocks of G, `2^16 · (2^32 + 2^24 + 2^16)`. -/
def digitBlockCount : ℕ := 2 ^ 48 + 2 ^ 40 + 2 ^ 32

/-- The length of a `flatMap` whose pieces all have length `k`. -/
theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : ℕ)
    (h : ∀ a ∈ l, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem a hb), List.length_cons]
    ring

/-- **The set is small.** There are `2^48 + 2^40 + 2^32` first blocks of G for one public seed,
counted with repetition. -/
theorem length_digitBlocks (S : Node) : (digitBlocks S).length = digitBlockCount := by
  have hp : ∀ ℓ : Fin 3, (positionsAt ℓ).length = 2 ^ treeBits ℓ * 2 ^ height ℓ := fun ℓ => by
    rw [positionsAt, length_flatMap_const _ _ (2 ^ height ℓ) (fun _ _ => by simp),
      List.length_range]
  have hb : ∀ p : Position, ((List.range 256).flatMap fun a => (List.range 256).map fun b =>
      digitBlockAt S p a.toUInt8 b.toUInt8).length = 256 * 256 := fun p => by
    rw [length_flatMap_const _ _ 256 (fun _ _ => by simp), List.length_range]
  have hl : ∀ ℓ : Fin 3, ((positionsAt ℓ).flatMap fun p =>
      (List.range 256).flatMap fun a => (List.range 256).map fun b =>
        digitBlockAt S p a.toUInt8 b.toUInt8).length =
        2 ^ treeBits ℓ * 2 ^ height ℓ * (256 * 256) := fun ℓ => by
    rw [length_flatMap_const _ _ (256 * 256) (fun p _ => hb p), hp]
  rw [digitBlocks, List.length_flatMap]
  simp only [hl]
  simp [List.finRange, List.ofFn_succ, treeBits, height, digitBlockCount]

/-- The first two bytes of a node. -/
theorem extract_two (V : Node) : V.toArray.extract 0 2 = #[V[0], V[1]] := by
  apply Array.ext (by simp)
  intro i h₁ h₂
  have hi : i < 2 := by simpa using h₁
  interval_cases i <;> simp

/-- A position of a path, rebuilt from the numbers of its tree and leaf. -/
theorem pathPos_eq (J : UInt32) (ℓ : Fin 3) :
    (⟨ℓ, (pathPos J ℓ).tree.toNat.toUInt32, (pathPos J ℓ).leaf.toNat.toUInt32⟩ : Position) =
      pathPos J ℓ := by
  have hl := pathPos_layer J ℓ
  generalize pathPos J ℓ = p at hl ⊢
  subst hl
  simp

/-- The tree of a position of a path is below `2 ^ treeBits` of its layer. -/
theorem pathPos_tree_lt (J : UInt32) (ℓ : Fin 3) :
    (pathPos J ℓ).tree.toNat < 2 ^ treeBits ℓ := by
  fin_cases ℓ
  · exact pathPos_zero_tree_lt J
  · exact pathPos_one_tree_lt J
  · simp [treeBits, pathPos_two_tree]

/-- **Membership.** The first block of G at a position of a path, for every signed node, is in
`digitBlocks S`. Key generation, signing and verification evaluate G at such positions only. -/
theorem digitPrefix_mem (S : Node) (J : UInt32) (ℓ : Fin 3) (V : Node) :
    (block (digitPrefix S (pathPos J ℓ).digitHash V) 0 : Vector UInt32 16) ∈ digitBlocks S := by
  rw [digitBlocks, List.mem_flatMap]
  refine ⟨ℓ, List.mem_finRange ℓ, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨pathPos J ℓ, ?_, ?_⟩
  · rw [positionsAt, List.mem_flatMap]
    refine ⟨(pathPos J ℓ).tree.toNat, List.mem_range.mpr (pathPos_tree_lt J ℓ), ?_⟩
    rw [List.mem_map]
    exact ⟨(pathPos J ℓ).leaf.toNat, List.mem_range.mpr (pathPos_leaf_lt J ℓ), pathPos_eq J ℓ⟩
  · rw [List.mem_flatMap]
    refine ⟨V[0].toNat, List.mem_range.mpr V[0].toNat_lt, ?_⟩
    rw [List.mem_map]
    refine ⟨V[1].toNat, List.mem_range.mpr V[1].toNat_lt, ?_⟩
    simp only [digitBlockAt, digitPrefix, extract_two, UInt8.ofNat_toNat]

/-! ## Birthday bound -/

/-- `n` independent uniform samples of `α`, the latest first. -/
def sampleList (α : Type) [SampleableType α] : ℕ → ProbComp (List α)
  | 0 => pure []
  | n + 1 => do
    let l ← sampleList α n
    let v ← $ᵗ α
    return v :: l

/-- A list of `n` samples has length `n`. -/
theorem length_of_mem_support_sampleList {α : Type} [SampleableType α] :
    ∀ (n : ℕ) {l : List α}, l ∈ support (sampleList α n) → l.length = n
  | 0, l, hl => by simp_all [sampleList]
  | n + 1, l, hl => by
    simp only [sampleList, support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff,
      exists_prop] at hl
    obtain ⟨l', hl', v, _, rfl⟩ := hl
    simp [length_of_mem_support_sampleList n hl']

/-- One more sample: the list is not distinct if it was not, or if the new sample is in it. -/
theorem prEvent_cons_not_nodup_le {α : Type} [SampleableType α] [DecidableEq α] (l : List α) :
    Pr{let y ← (do let v ← ($ᵗ α : ProbComp α); return v :: l)}[¬ y.Nodup] ≤
      (if l.Nodup then 0 else 1) + Pr{let v ← ($ᵗ α : ProbComp α)}[v ∈ l] := by
  by_cases hl : l.Nodup
  · simp only [hl, ite_true, zero_add]
    refine prEvent_bind_le_prefix _ _ _ _ fun v _ y hy hn => ?_
    simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    simpa [List.nodup_cons, hl] using hn
  · simp only [hl, ite_false]
    exact le_add_right (prEvent_le_one _)

/-- **Birthday bound.** `n` independent uniform samples are not all distinct with probability at
most `C(n, 2) · ε`, when each value has probability at most `ε`. -/
theorem prEvent_not_nodup_sampleList_le {α : Type} [SampleableType α] [DecidableEq α] {ε : ℝ≥0∞}
    (hε : ∀ a : α, Pr{let x ← ($ᵗ α : ProbComp α)}[x = a] ≤ ε) :
    ∀ n : ℕ, Pr{let l ← sampleList α n}[¬ l.Nodup] ≤ n.choose 2 * ε
  | 0 => by simp [sampleList]
  | n + 1 => by
    have ih := prEvent_not_nodup_sampleList_le hε n
    have hmem : ∀ l ∈ support (sampleList α n),
        Pr{let v ← ($ᵗ α : ProbComp α)}[v ∈ l] ≤ n * ε := fun l hl => by
      have := prEvent_exists_mem_list_le ($ᵗ α : ProbComp α) l (fun b x => x = b)
        (fun b _ => hε b)
      rw [length_of_mem_support_sampleList n hl] at this
      simpa only [exists_eq_right'] using this
    have hfirst : ∑' l, Pr{let z ← sampleList α n}[z = l] * (if l.Nodup then 0 else 1) =
        Pr{let l ← sampleList α n}[¬ l.Nodup] := by
      rw [prEvent_eq_tsum_ite]
      refine tsum_congr fun l => ?_
      by_cases hl : l.Nodup <;> simp [hl]
    have hs : sampleList α (n + 1) =
        sampleList α n >>= fun l => (do let v ← ($ᵗ α : ProbComp α); return v :: l) := rfl
    calc Pr{let l ← sampleList α (n + 1)}[¬ l.Nodup]
        = ∑' l, Pr{let z ← sampleList α n}[z = l] *
            Pr{let y ← (do let v ← ($ᵗ α : ProbComp α); return v :: l)}[¬ y.Nodup] := by
          rw [hs, prEvent_bind_eq_tsum]
      _ ≤ ∑' l, Pr{let z ← sampleList α n}[z = l] *
            ((if l.Nodup then 0 else 1) + Pr{let v ← ($ᵗ α : ProbComp α)}[v ∈ l]) :=
          tsum_le_tsum fun l => by gcongr; exact prEvent_cons_not_nodup_le l
      _ = Pr{let l ← sampleList α n}[¬ l.Nodup] +
            ∑' l, Pr{let z ← sampleList α n}[z = l] * Pr{let v ← ($ᵗ α : ProbComp α)}[v ∈ l] := by
          simp only [mul_add]
          rw [tsum_add, hfirst]
      _ ≤ n.choose 2 * ε + n * ε :=
          add_le_add ih (tsum_prEvent_mul_le_of_forall_mem_support _ hmem)
      _ = (n + 1).choose 2 * ε := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, add_mul, add_comm]

/-! ## The loss of G -/

set_option exponentiation.threshold 400 in
/-- A uniform chaining value of BLAKE2s takes each value with probability `2^-256`. -/
theorem prEvent_chain_eq (a : Vector UInt32 8) :
    Pr{let x ← ($ᵗ Vector UInt32 8 : ProbComp (Vector UInt32 8))}[x = a] = 1 / 2 ^ 256 := by
  rw [SampleableType.prEvent_uniformSample_eq_singleton_natCard, Nat.card_arrayVector]
  have h32 : Nat.card UInt32 = 2 ^ 32 := by
    rw [Nat.card_eq_fintype_card, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt32]
  rw [h32, ← pow_mul, one_div]
  norm_num

/-- `C(N_S, 2) ≤ 2^96`. -/
theorem choose_digitBlockCount_le : digitBlockCount.choose 2 ≤ 2 ^ 96 := by
  rw [Nat.choose_two_right]
  norm_num [digitBlockCount]

set_option exponentiation.threshold 400 in
/-- `n ≤ N_S` independent uniform chaining values of BLAKE2s collide with probability at most
`C(N_S, 2) / 2^256 ≤ 2^-160`. -/
theorem prEvent_chainCollision_le {n : ℕ} (hn : n ≤ digitBlockCount) :
    Pr{let l ← sampleList (Vector UInt32 8) n}[¬ l.Nodup] ≤ 1 / 2 ^ 160 := by
  refine (prEvent_not_nodup_sampleList_le (fun a => (prEvent_chain_eq a).le) _).trans ?_
  have hc : (n.choose 2 : ℝ≥0∞) ≤ 2 ^ 96 := by
    have := (Nat.choose_le_choose 2 hn).trans choose_digitBlockCount_le
    exact_mod_cast this
  calc (n.choose 2 : ℝ≥0∞) * (1 / 2 ^ 256)
      ≤ 2 ^ 96 * (1 / 2 ^ 256) := by gcongr
    _ = 1 / 2 ^ 160 := by
      rw [show (2 : ℝ≥0∞) ^ 256 = 2 ^ 96 * 2 ^ 160 by norm_num, one_div, one_div,
        ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
        ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-- **The loss of G.** The chaining values of the distinct first blocks of G for one public seed,
sampled as independent uniform values of BLAKE2s before the adversary runs, collide with
probability at most `C(N_S, 2) / 2^256 ≤ 2^-160`, whatever the number of queries. -/
theorem prEvent_digitCollision_le (S : Node) :
    Pr{let l ← sampleList (Vector UInt32 8) (digitBlocks S).dedup.length}[¬ l.Nodup] ≤
      1 / 2 ^ 160 :=
  prEvent_chainCollision_le ((List.dedup_sublist _).length_le.trans (length_digitBlocks S).le)

end ROM.B6C
