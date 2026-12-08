import Surface.Spec.Wots
import Roadmap.L1
import Numerics.Num1
import Mathlib.Data.FinEnum
import Mathlib.SetTheory.Cardinal.Finite
import Roadmap.Attr

/-!
# L1 for WOTS+C

The fixed-sum slice (53, 8, 232) with leading bit zero is an antichain.

Plan: `fv/plans/lemmas.md` (extraction).

L1 on the specification's own digit function `digits`:

* every digit is below 8 (`digit_lt`);
* the leading bit and the 53 digits determine the node (`eq_of_bit0_digits`), so qualifying
  nodes with one digit vector are equal (`eq_of_digits_eq`);
* for qualifying `G ≠ G'`, `G'` has a strictly smaller digit than `G` somewhere
  (`exists_digit_lt`, `l1Property`);
* `nodeEquiv` is a bijection between nodes and `Fin 2 × (Fin 53 → Fin 8)` (leading bit and
  digits), under which `qualifies` is membership in `Numerics.Num1.accept 53 8 232`; the number of
  qualifying nodes is `|S_{53,8,232}|` (`card_qualifies`).
-/

namespace Bonsai.L1WotsC

open Surface.Spec

/-! ## Bits and digits -/

theorem bits_zero (data : Bytes) (s : Nat) : bits data s 0 = 0 := rfl

theorem bits_succ (data : Bytes) (s n : Nat) :
    bits data s (n + 1) = 2 * bits data s n + bit data (s + n) := by
  simp [bits, List.range_succ, List.foldl_append]

theorem bit_lt (data : Bytes) (i : Nat) : bit data i < 2 := Nat.mod_lt _ (by decide)

theorem bits_lt (data : Bytes) (s n : Nat) : bits data s n < 2 ^ n := by
  induction n with
  | zero => simp [bits_zero]
  | succ n ih =>
    rw [bits_succ, Nat.pow_succ]
    have := bit_lt data (s + n)
    omega

/-- Digit `i` from its three bits, most significant first. -/
theorem digit_eq (G : Node) (i : Nat) :
    digit G i = 4 * bit G.toArray (1 + 3 * i) + 2 * bit G.toArray (1 + 3 * i + 1)
      + bit G.toArray (1 + 3 * i + 2) := by
  simp only [digit, leadingZeroBits, digitBits, bits_succ, bits_zero, Nat.add_zero]
  omega

/-- Every digit is below `w = 8`. -/
theorem digit_lt (G : Node) (i : Nat) : digit G i < 8 := bits_lt _ _ 3

/-- Every entry of the digit vector is below `w = 8`. -/
theorem digits_lt (G : Node) (i : Fin 53) : (digits G)[i] < 8 := by
  simpa [digits] using digit_lt G i

theorem leadingBitZero_iff (G : Node) : leadingBitZero G = true ↔ bit G.toArray 0 = 0 := by
  simp [leadingBitZero, leadingZeroBits, bits_succ, bits_zero]

/-- The sum of the digit vector as a sum over `Fin 53`. -/
theorem digits_sum (G : Node) : (digits G).sum = ∑ i : Fin 53, digit G i := by
  rw [← Vector.sum_toList, digits, Vector.toList_ofFn, List.sum_ofFn]

/-! ## The bits determine the node -/

/-- A node is determined by its 160 bits. -/
theorem eq_of_bit_eq {G G' : Node} (h : ∀ p < 160, bit G.toArray p = bit G'.toArray p) :
    G = G' := by
  apply Vector.ext
  intro j hj
  have key : ∀ k < 8, G[j].toNat / 2 ^ (7 - k) % 2 = G'[j].toNat / 2 ^ (7 - k) % 2 := by
    intro k hk
    have h1 := h (8 * j + k) (by omega)
    have e1 : (8 * j + k) / 8 = j := by omega
    have e2 : (8 * j + k) % 8 = k := by omega
    simp only [bit, e1, e2] at h1
    simpa [Array.getD, hj] using h1
  have h0 := key 0 (by decide)
  have h1 := key 1 (by decide)
  have h2 := key 2 (by decide)
  have h3 := key 3 (by decide)
  have h4 := key 4 (by decide)
  have h5 := key 5 (by decide)
  have h6 := key 6 (by decide)
  have h7 := key 7 (by decide)
  have b := G[j].toNat_lt
  have b' := G'[j].toNat_lt
  simp only [Nat.reduceSub, Nat.reducePow, Nat.div_one] at h0 h1 h2 h3 h4 h5 h6 h7 b b'
  apply UInt8.toNat_inj.mp
  omega

/-- The leading bit and the 53 digits determine the node. -/
theorem eq_of_bit0_digits {G G' : Node} (h0 : bit G.toArray 0 = bit G'.toArray 0)
    (h : digits G = digits G') : G = G' := by
  apply eq_of_bit_eq
  intro p hp
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · exact h0
  · have hi : (p - 1) / 3 < 53 := by omega
    have hd : digit G ((p - 1) / 3) = digit G' ((p - 1) / 3) := by
      have := congrArg (fun v : Vector Nat 53 => v[(p - 1) / 3]) h
      simpa [digits] using this
    rw [digit_eq, digit_eq] at hd
    have := bit_lt G.toArray (1 + 3 * ((p - 1) / 3))
    have := bit_lt G.toArray (1 + 3 * ((p - 1) / 3) + 1)
    have := bit_lt G.toArray (1 + 3 * ((p - 1) / 3) + 2)
    have := bit_lt G'.toArray (1 + 3 * ((p - 1) / 3))
    have := bit_lt G'.toArray (1 + 3 * ((p - 1) / 3) + 1)
    have := bit_lt G'.toArray (1 + 3 * ((p - 1) / 3) + 2)
    have hr : p % 3 = 1 ∨ p % 3 = 2 ∨ p % 3 = 0 := by omega
    rcases hr with hr | hr | hr
    · have e : p = 1 + 3 * ((p - 1) / 3) := by omega
      rw [e]; omega
    · have e : p = 1 + 3 * ((p - 1) / 3) + 1 := by omega
      rw [e]; omega
    · have e : p = 1 + 3 * ((p - 1) / 3) + 2 := by omega
      rw [e]; omega

/-! ## L1 for qualifying digit hashes -/

theorem qualifies_iff (G : Node) :
    qualifies G = true ↔ bit G.toArray 0 = 0 ∧ (digits G).sum = 232 := by
  simp [qualifies, leadingBitZero_iff, digitSum]

/-- **L1 (WOTS+C)**: qualifying digit hashes with one digit vector are equal. -/
theorem eq_of_digits_eq {G G' : Node} (hG : qualifies G = true) (hG' : qualifies G' = true)
    (h : digits G = digits G') : G = G' :=
  eq_of_bit0_digits (((qualifies_iff G).mp hG).1.trans ((qualifies_iff G').mp hG').1.symm) h

/-- **L1 (WOTS+C)**: for qualifying digit hashes with different digit vectors, the second has a
strictly smaller digit than the first somewhere. -/
theorem exists_digit_lt_of_digits_ne {G G' : Node} (hG : qualifies G = true)
    (hG' : qualifies G' = true) (h : digits G ≠ digits G') :
    ∃ i : Fin 53, (digits G')[i] < (digits G)[i] := by
  refine Roadmap.L1.Vector.exists_lt_of_sum_eq ?_ h
  rw [Vector.sum_toList, Vector.sum_toList, ((qualifies_iff G).mp hG).2,
    ((qualifies_iff G').mp hG').2]

/-- **L1 (WOTS+C)**: for distinct qualifying digit hashes `G ≠ G'`, `G'` has a strictly smaller
digit than `G` somewhere. -/
theorem exists_digit_lt {G G' : Node} (hG : qualifies G = true) (hG' : qualifies G' = true)
    (h : G ≠ G') : ∃ i : Fin 53, (digits G')[i] < (digits G)[i] :=
  exists_digit_lt_of_digits_ne hG hG' fun hd => h (eq_of_digits_eq hG hG' hd)

/-- **L1 (WOTS+C)**: the digit vector, on qualifying digit hashes, has the property of L1. -/
@[roadmap "L1"]
theorem l1Property :
    Roadmap.L1.L1Property (fun (G : {G : Node // qualifies G = true}) (i : Fin 53) =>
      (digits G.1)[i]) := by
  intro G G' h
  exact exists_digit_lt G.2 G'.2 fun h' => h (Subtype.ext h')

/-! ## Counting qualifying nodes (PROB4) -/

/-- A node read as its leading bit and its 53 digits. -/
def toBitDigits (G : Node) : Fin 2 × (Fin 53 → Fin 8) :=
  (⟨bit G.toArray 0, bit_lt _ _⟩, fun i => ⟨digit G i, digit_lt G i⟩)

theorem toBitDigits_injective : Function.Injective toBitDigits := by
  intro G G' h
  simp only [toBitDigits, Prod.mk.injEq, Fin.mk.injEq, funext_iff] at h
  refine eq_of_bit0_digits h.1 (Vector.ext fun i hi => ?_)
  simpa [digits] using h.2 ⟨i, hi⟩

/-- Nodes as functions from `Fin 20` to bytes. -/
def nodeEquivFun : Node ≃ (Fin 20 → UInt8) where
  toFun v i := v[i]
  invFun f := Vector.ofFn f
  left_inv v := by ext i hi; simp
  right_inv f := by funext i; simp

theorem natCard_node : Nat.card Node = 2 ^ 160 := by
  rw [Nat.card_congr nodeEquivFun, Nat.card_eq_fintype_card, Fintype.card_fun,
    ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt8, Fintype.card_fin, ← pow_mul]

instance : Finite Node := Finite.of_equiv _ nodeEquivFun.symm

theorem toBitDigits_bijective : Function.Bijective toBitDigits := by
  refine toBitDigits_injective.bijective_of_nat_card_le ?_
  rw [natCard_node, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun]
  simp only [Fintype.card_fin]
  norm_num

/-- **PROB4**: the bijection between nodes and their leading bit and 53 digits. -/
noncomputable def nodeEquiv : Node ≃ Fin 2 × (Fin 53 → Fin 8) :=
  Equiv.ofBijective toBitDigits toBitDigits_bijective

/-- **PROB4**: a node qualifies exactly when its leading bit and digits are accepted: leading bit
zero and digit vector in the slice `S_{53,8,232}`. -/
theorem qualifies_iff_mem_accept (G : Node) :
    qualifies G = true ↔ nodeEquiv G ∈ Numerics.Num1.accept 53 8 232 := by
  rw [qualifies_iff, digits_sum]
  show _ ↔ toBitDigits G ∈ Numerics.Num1.accept 53 8 232
  simp only [Numerics.Num1.accept, Finset.mem_filter, Finset.mem_univ, true_and, toBitDigits,
    Fin.ext_iff, Fin.val_zero]

/-- **PROB4**: the number of qualifying nodes is `|S_{53,8,232}|`. -/
@[roadmap "PROB4"]
theorem card_qualifies :
    Nat.card {G : Node // qualifies G = true} = (Numerics.Num1.slice 53 8 232).card := by
  rw [Nat.card_congr (nodeEquiv.subtypeEquiv qualifies_iff_mem_accept)]
  refine (Nat.card_eq_finsetCard _).trans ?_
  rw [Numerics.Num1.accept_eq, Finset.card_product, Finset.card_singleton, Nat.one_mul]

end Bonsai.L1WotsC
