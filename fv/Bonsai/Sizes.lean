import Surface.Spec.Pruning
import Mathlib.Data.FinEnum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# Sizes, layout and live positions

Functional theorems on sizes, the signature layout and pruning.

Plan: `fv/plans/lemmas.md` (functional theorems); spec sections 1.4, 2 and 7.

* Sizes: `signatureBytes_eq` (`7812 = 20 + 18·220 + 3·1064 + 32·20`), the sizes of a FORS proof
  and a one-time signature, `chainSteps_layer` (`139 = 53·7 − 232`).
* Layout: `offset_table` (the values of the table of spec section 7) and the tiling equations
  `offsetFors_eq` to `offsetPath_end`: each field starts where the previous one ends, the first
  at 0 and the last ending at 7,812.
* Pruning: `isLive_iff` (`J & 0xFE008080 = 0` exactly when the leaf of every layer is in the live
  slice, with the positions threaded as in signing and verification) and `card_isLive`
  (`2^23` live positions).
-/

namespace Bonsai.Sizes

open Surface.Spec

/-! ## Sizes (spec sections 2 and 7) -/

/-- A FORS proof is a secret and ten siblings: `220 = 20·(1 + 10)`. -/
theorem forsProofBytes_eq : forsProofBytes = nodeBytes * (1 + forsHeight) := rfl

/-- A one-time signature is a counter and 53 chain values: `1064 = 4 + 53·20`. -/
theorem otsBytes_eq : otsBytes = counterBytes + chains * nodeBytes := rfl

/-- A public key is `S || PK.root`: `40 = 2·20`. -/
theorem publicKeyBytes_eq : publicKeyBytes = 2 * nodeBytes := rfl

/-- The signature size: `7812 = 20 + 18·220 + 3·1064 + 32·20`. -/
theorem signatureBytes_eq : signatureBytes = 20 + 18 * 220 + 3 * 1064 + 32 * 20 := rfl

/-- The signature size from the parameters: R, the FORS proofs, the one-time signatures and the
32 authentication path nodes. -/
theorem signatureBytes_eq_params :
    signatureBytes = nodeBytes + forsTrees * forsProofBytes + numLayers * otsBytes
      + (height 0 + height 1 + height 2) * nodeBytes := rfl

/-- The hypertree has 32 levels. -/
theorem height_sum : height 0 + height 1 + height 2 = 32 := rfl

/-- `139 = 53·7 − 232` chain steps per layer between the digits and the chain ends. -/
theorem chainSteps_layer : chains * chainSteps - digitSum = 139 := rfl

/-- The digit hash has `1 + 53·3 = 160` bits: the leading bit and the digits. -/
theorem digitHash_bits : leadingZeroBits + chains * digitBits = 8 * nodeBytes := rfl

/-! ## The offset table (spec section 7) -/

/-- The offsets of spec section 7. -/
theorem offset_table :
    offsetR = 0 ∧ offsetFors = 20 ∧ offsetOts 0 = 3980 ∧ offsetPath 0 = 5044 ∧
      offsetOts 1 = 5204 ∧ offsetPath 1 = 6268 ∧ offsetOts 2 = 6428 ∧ offsetPath 2 = 7492 ∧
      signatureBytes = 7812 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The randomizer R is the first field. -/
theorem offsetR_eq : offsetR = 0 := rfl

/-- The FORS proofs follow R. -/
theorem offsetFors_eq : offsetFors = offsetR + nodeBytes := rfl

/-- The counter of layer 0 follows the FORS proofs. -/
theorem offsetOts_zero : offsetOts 0 = offsetFors + forsTrees * forsProofBytes := rfl

/-- In each layer, the path follows the counter and chain values. -/
theorem offsetPath_eq (layer : Fin 3) : offsetPath layer = offsetOts layer + otsBytes := by
  fin_cases layer <;> rfl

/-- The counter of layer 1 follows the path of layer 0. -/
theorem offsetOts_one : offsetOts 1 = offsetPath 0 + height 0 * nodeBytes := rfl

/-- The counter of layer 2 follows the path of layer 1. -/
theorem offsetOts_two : offsetOts 2 = offsetPath 1 + height 1 * nodeBytes := rfl

/-- The path of layer 2 ends the signature. -/
theorem offsetPath_end : offsetPath 2 + height 2 * nodeBytes = signatureBytes := rfl

/-! ## Live positions (spec section 1.4) -/

/-- The position at layer `layer` of the hypertree index `J`, as signing and verification thread
it: layer 0 reads `J`, and each higher layer reads the tree number of the layer below. -/
def layerPosition (J : UInt32) : Fin 3 → Position
  | 0 => position 0 J
  | 1 => position 1 (position 0 J).tree
  | 2 => position 2 (position 1 (position 0 J).tree).tree

/-- The leaves of the three layers as numbers. -/
theorem leaf_toNat (J : UInt32) :
    ((layerPosition J 0).leaf.toNat = J.toNat % 256) ∧
      ((layerPosition J 1).leaf.toNat = J.toNat / 256 % 256) ∧
      ((layerPosition J 2).leaf.toNat = J.toNat / 65536 % 65536) := by
  simp [layerPosition, position, height, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul]

/-- The mask `0xFE008080` clears a 32-bit number exactly when its bits 7, 15 and 25 to 31 are
zero. -/
theorem and_mask_eq_zero_iff (x : Nat) (hx : x < 2 ^ 32) :
    x &&& 0xFE008080 = 0 ↔ x % 256 < 128 ∧ x / 256 % 256 < 128 ∧ x / 65536 % 65536 < 512 := by
  have hb : ∀ i, (x &&& 0xFE008080).testBit i = (x.testBit i && (0xFE008080 : Nat).testBit i) :=
    fun i => Nat.testBit_and x _ i
  have hhigh : ∀ i, 32 ≤ i → (0xFE008080 : Nat).testBit i = false := fun i hi =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hi))
  constructor
  · intro h
    have hz : ∀ i, x.testBit i = true → (0xFE008080 : Nat).testBit i = false := by
      intro i hi
      have := hb i
      rw [h, Nat.zero_testBit, hi, Bool.true_and] at this
      exact this.symm
    have hbit : ∀ i, (0xFE008080 : Nat).testBit i = true → x / 2 ^ i % 2 = 0 := by
      intro i hm
      have h1 : x.testBit i = false := by
        cases hxi : x.testBit i
        · rfl
        · rw [hz i hxi] at hm; exact absurd hm (by decide)
      rw [Nat.testBit_eq_decide_div_mod_eq] at h1
      simpa using h1
    have := hbit 7 (by decide)
    have := hbit 15 (by decide)
    have := hbit 25 (by decide)
    have := hbit 26 (by decide)
    have := hbit 27 (by decide)
    have := hbit 28 (by decide)
    have := hbit 29 (by decide)
    have := hbit 30 (by decide)
    have := hbit 31 (by decide)
    simp only [Nat.reducePow] at *
    omega
  · rintro ⟨h0, h1, h2⟩
    apply Nat.eq_of_testBit_eq
    intro i
    rw [hb, Nat.zero_testBit]
    by_cases hi : i < 32
    · have hm : (0xFE008080 : Nat).testBit i = true → i = 7 ∨ i = 15 ∨ 25 ≤ i := by
        interval_cases i <;> decide
      cases hmi : (0xFE008080 : Nat).testBit i
      · rw [Bool.and_false]
      · rw [Bool.and_true, Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
        rcases hm hmi with rfl | rfl | h25
        · omega
        · omega
        · interval_cases i <;> omega
    · rw [hhigh i (by omega), Bool.and_false]

/-- `isLive` on the number `J`. -/
theorem isLive_iff_toNat (J : UInt32) : isLive J = true ↔ J.toNat &&& 0xFE008080 = 0 := by
  simp only [isLive, prunedPositionBits, beq_iff_eq]
  rw [← UInt32.toNat_inj, UInt32.toNat_and]
  rfl

/-- **Pruning**: a position `J` is live, `J & 0xFE008080 = 0`, exactly when at every layer the
leaf of `J` is in the live slice. -/
theorem isLive_iff (J : UInt32) :
    isLive J = true ↔ ∀ layer : Fin 3, inLiveSlice layer (layerPosition J layer).leaf = true := by
  obtain ⟨e0, e1, e2⟩ := leaf_toNat J
  have hJ := isLive_iff_toNat J
  rw [hJ, and_mask_eq_zero_iff _ J.toNat_lt_size]
  constructor
  · rintro ⟨h0, h1, h2⟩ layer
    fin_cases layer
    · simp [inLiveSlice, liveHeight, e0, h0]
    · simp [inLiveSlice, liveHeight, e1, h1]
    · simp [inLiveSlice, liveHeight, e2, h2]
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [inLiveSlice, liveHeight, decide_eq_true_eq, e0, e1, e2] at h0 h1 h2
    exact ⟨h0, h1, h2⟩

/-- The live position with leaf `a` at layer 0, `b` at layer 1 and `c` at layer 2. -/
def livePosition (abc : Fin 128 × Fin 128 × Fin 512) : UInt32 :=
  (abc.1.val + 256 * abc.2.1.val + 65536 * abc.2.2.val).toUInt32

theorem livePosition_toNat (abc : Fin 128 × Fin 128 × Fin 512) :
    (livePosition abc).toNat = abc.1.val + 256 * abc.2.1.val + 65536 * abc.2.2.val := by
  have := abc.1.isLt
  have := abc.2.1.isLt
  have := abc.2.2.isLt
  simp only [livePosition, Nat.toUInt32_eq, UInt32.toNat_ofNat']
  apply Nat.mod_eq_of_lt
  omega

theorem livePosition_injective : Function.Injective livePosition := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  have h1 := congrArg UInt32.toNat h
  rw [livePosition_toNat, livePosition_toNat] at h1
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have := a'.isLt
  have := b'.isLt
  have := c'.isLt
  dsimp only at h1
  simp only [Prod.mk.injEq, Fin.ext_iff]
  omega

theorem isLive_iff_mem_range (J : UInt32) :
    isLive J = true ↔ ∃ abc, livePosition abc = J := by
  have hJ := isLive_iff_toNat J
  have hlt := J.toNat_lt_size
  simp only [UInt32.size] at hlt
  rw [hJ, and_mask_eq_zero_iff _ hlt]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨(⟨J.toNat % 256, h0⟩, ⟨J.toNat / 256 % 256, h1⟩, ⟨J.toNat / 65536 % 65536, h2⟩), ?_⟩
    apply UInt32.toNat_inj.mp
    rw [livePosition_toNat]
    dsimp only
    omega
  · rintro ⟨⟨a, b, c⟩, rfl⟩
    rw [livePosition_toNat]
    have := a.isLt
    have := b.isLt
    have := c.isLt
    omega

/-- **Pruning**: exactly `2^23` positions are live. -/
theorem card_isLive : (Finset.univ.filter fun J : UInt32 => isLive J = true).card = 2 ^ 23 := by
  have h : (Finset.univ.filter fun J : UInt32 => isLive J = true)
      = Finset.univ.image livePosition := by
    ext J
    simp [isLive_iff_mem_range]
  rw [h, Finset.card_image_of_injective _ livePosition_injective, Finset.card_univ,
    Fintype.card_prod, Fintype.card_prod]
  simp only [Fintype.card_fin]
  rfl

end Bonsai.Sizes
