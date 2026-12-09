import Refinement.Wots
import Refinement.Popcount
import Refinement.SignerStatement

/-!
# Refinement of the signer's counter search

`wots::smallest_counter` in `src/wots.rs` is the search of an honest signer for the counter of a
one-time signature. This file proves that it computes `Surface.Spec.otsCounter`, the search of the
specification: the same counter and digits when a counter qualifies, and a panic when the
specification's search is exhausted. `Refinement/SignerStatement.lean` has the statements.

The search reads the first 20 bytes of each digit hash as five big-endian words. `WordsOf` relates
the words to the bytes, bit by bit. The lemmas, in order:

- the digit sum from masks and population counts (`wots::count_ones`, `wots::sum_of_digits`) is
  the sum of the digits (`maskedSum_sum`, `sum_of_digits_spec`);
- the digits from the words (`wots::digits_from_words`) are the digits of the specification;
- one attempt (`DigitSearch::try_counter`) and the loop over counters (`wots::first_counter`).
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open Surface.Spec
open zpq_blake2_160

/-! ## Words, masks and digits on natural numbers -/

/-- Bit `b` of the words `w`, numbered from the most significant bit of the first word. -/
def wordBit (w : Nat → Nat) (b : Nat) : Nat := w (b / 32) / 2 ^ (31 - b % 32) % 2

/-- The mask of bit `k` of every digit in word `i`: `DIGIT_BIT_MASKS[k][i]` of `src/wots.rs`. -/
def digitMask : Nat → Nat → Nat
  | 0, 0 => 0x49249249 | 0, 1 => 0x24924924 | 0, 2 => 0x92492492 | 0, 3 => 0x49249249
  | 0, 4 => 0x24924924
  | 1, 0 => 0x24924924 | 1, 1 => 0x92492492 | 1, 2 => 0x49249249 | 1, 3 => 0x24924924
  | 1, 4 => 0x92492492
  | 2, 0 => 0x12492492 | 2, 1 => 0x49249249 | 2, 2 => 0x24924924 | 2, 3 => 0x92492492
  | 2, 4 => 0x49249249
  | _, _ => 0

/-- The weighted count of the set bits of word `i` under its three masks. -/
def maskedSum (w : Nat → Nat) (i : Nat) : Nat :=
  4 * Popcount.pop 32 (w i &&& digitMask 0 i) + 2 * Popcount.pop 32 (w i &&& digitMask 1 i) +
    Popcount.pop 32 (w i &&& digitMask 2 i)

/-- Digit `c` read from the words: the three bits from bit `1 + 3c`. -/
def wordDigit (w : Nat → Nat) (c : Nat) : Nat :=
  4 * wordBit w (1 + 3 * c) + 2 * wordBit w (2 + 3 * c) + wordBit w (3 + 3 * c)

/-- The weighted counts of the five words add up to the sum of the 53 digits: every bit of a
digit lies under the mask of its weight in one word, and the masks select nothing else. -/
theorem maskedSum_sum (w : Nat → Nat) :
    ((List.range 5).map (maskedSum w)).sum = ((List.range 53).map (wordDigit w)).sum := by
  simp only [maskedSum, wordDigit, wordBit, Popcount.pop_and, digitMask, List.range_succ,
    List.range_zero, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, List.nil_append]
  norm_num
  ring

/-! ## `count_ones` and `sum_of_digits` -/

/-- `wots::count_ones` counts the set bits. -/
@[step]
theorem count_ones_spec (x : U32) :
    wots.count_ones x ⦃ r => r.val = Popcount.pop 32 x.val ∧ r.val ≤ 32 ⦄ := by
  unfold wots.count_ones
  step*
  · rw [i1_post, UScalar.val_and, i_post]
    exact Nat.le_trans Nat.and_le_left (Nat.shiftRight_le _ _)
  · have h2 : i2.val ≤ 858993459 := by rw [i2_post, UScalar.val_and]; exact Nat.and_le_right
    have h4 : i4.val ≤ 858993459 := by rw [i4_post, UScalar.val_and]; exact Nat.and_le_right
    scalar_tac
  · have h2 : i2.val ≤ 858993459 := by rw [i2_post, UScalar.val_and]; exact Nat.and_le_right
    have h4 : i4.val ≤ 858993459 := by rw [i4_post, UScalar.val_and]; exact Nat.and_le_right
    have h5 : i5.val ≤ x2.val := by rw [i5_post]; exact Nat.shiftRight_le _ _
    scalar_tac
  · refine (fun h => ⟨h, h ▸ Popcount.pop_le 32 x.val⟩) ?_
    rw [← Popcount.swar_eq x.val (by scalar_tac)]
    simp only [Popcount.swar, r_post, i7_post, core.num.U32.wrapping_mul_val_eq, x3_post,
      UScalar.val_and, i6_post, i5_post, x2_post, i2_post, i4_post, i3_post, x1_post, i1_post,
      i_post]
    simp [U32.size_eq]


/-- The weighted count of one word is at most `7 · 32`. -/
theorem maskedSum_le (w : Nat → Nat) (i : Nat) : maskedSum w i ≤ 224 := by
  have h0 := Popcount.pop_le 32 (w i &&& digitMask 0 i)
  have h1 := Popcount.pop_le 32 (w i &&& digitMask 1 i)
  have h2 := Popcount.pop_le 32 (w i &&& digitMask 2 i)
  unfold maskedSum
  omega

/-- The numbers that the Rust words hold. -/
def wordsVal (words : Std.Array U32 5#usize) (i : Nat) : Nat := words.val[i]!.val

/-- Row `k` of `DIGIT_BIT_MASKS` holds the masks `digitMask k`. -/
@[step]
theorem masks_index_spec (k : Usize) (hk : k.val < 3) :
    Array.index_usize wots.DIGIT_BIT_MASKS k
      ⦃ a => ∀ i < 5, a.val[i]!.val = digitMask k.val i ⦄ := by
  simp only [global_simps]
  rcases usize_cases3 k hk with rfl | rfl | rfl <;> step* <;>
    obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  all_goals simp_all [digitMask]

/-- The loop of `wots::sum_of_digits`, from a state that holds the weighted counts of the first
words. -/
theorem sum_of_digits_loop_spec (words : Std.Array U32 5#usize)
    (iter : core.ops.range.Range Usize) (sum : U32) (hend : iter.end = 5#usize)
    (hstart : iter.start.val ≤ 5)
    (hs : sum.val = ((List.range iter.start.val).map (maskedSum (wordsVal words))).sum)
    (hb : sum.val ≤ 224 * iter.start.val) :
    wots.sum_of_digits_loop iter words sum ⦃ r =>
      r.val = ((List.range 5).map (maskedSum (wordsVal words))).sum ⦄ := by
  unfold wots.sum_of_digits_loop
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range Usize × U32) => 5 - q.1.start.val)
    (inv := fun (q : core.ops.range.Range Usize × U32) =>
      q.1.end = 5#usize ∧ q.1.start.val ≤ 5 ∧
      q.2.val = ((List.range q.1.start.val).map (maskedSum (wordsVal words))).sum ∧
      q.2.val ≤ 224 * q.1.start.val)
  · rintro ⟨iter, sum⟩ ⟨hend, hstart, hs, hb⟩
    simp only at hend hstart hs hb ⊢
    unfold wots.sum_of_digits_loop.body
    step
    by_cases hlt : iter.start.val < iter.end.val
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      have hlt' : iter.start.val < 5 := by scalar_tac
      simp only
      step*
      have hw : word.val = wordsVal words iter.start.val := by
        have hl : iter.start.val < words.val.length := by scalar_tac
        rw [word_post, wordsVal, getElem!_pos words.val _ hl]
      have hm : ∀ (m : U32) (a : Std.Array U32 5#usize) (k : Nat),
          (∀ i < 5, a.val[i]!.val = digitMask k i) → m = a.val[iter.start.val]! →
          m.val = digitMask k iter.start.val := fun m a k ha e => e ▸ ha _ hlt'
      have e0 : i = a.val[iter.start.val]! := by
        rw [i_post, getElem!_pos a.val _ (by scalar_tac)]
      have e1 : i4 = a1.val[iter.start.val]! := by
        rw [i4_post, getElem!_pos a1.val _ (by scalar_tac)]
      have e2 : i9 = a2.val[iter.start.val]! := by
        rw [i9_post, getElem!_pos a2.val _ (by scalar_tac)]
      have hterm : i12.val = maskedSum (wordsVal words) iter.start.val := by
        rw [i12_post, i8_post, i3_post, i7_post, i2_post, i6_post, i11_post, i1_post, i5_post,
          i10_post, UScalar.val_and, UScalar.val_and, UScalar.val_and, hw,
          hm i a 0 a_post e0, hm i4 a1 1 a1_post e1, hm i9 a2 2 a2_post e2]
        rfl
      have hle := maskedSum_le (wordsVal words) iter.start.val
      refine ⟨by simp_all, by scalar_tac, ?_, by scalar_tac, by scalar_tac⟩
      rw [sum1_post, hst, List.range_succ, List.map_append, List.sum_append, ← hs, hterm]
      simp
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      have h5 : iter.start.val = 5 := by scalar_tac
      step*
  · exact ⟨hend, hstart, hs, hb⟩

/-- `wots::sum_of_digits` is the sum of the 53 digits read from the words. -/
@[step]
theorem sum_of_digits_spec (words : Std.Array U32 5#usize) :
    wots.sum_of_digits words ⦃ r =>
      r.val = ((List.range 53).map (wordDigit (wordsVal words))).sum ⦄ := by
  rw [← maskedSum_sum]
  exact sum_of_digits_loop_spec words { start := 0#usize, «end» := 5#usize } 0#u32 rfl
    (by simp) (by simp) (by simp)

/-! ## `digits_from_words` -/

/-- `wots::word_bit` reads one bit of the words. -/
@[step]
theorem word_bit_spec (words : Std.Array U32 5#usize) (b : Usize) (h : b.val < 160) :
    wots.word_bit words b ⦃ r => r.val = wordBit (wordsVal words) b.val ⦄ := by
  unfold wots.word_bit
  step*
  have hl : i.val < words.val.length := by scalar_tac
  rw [UScalar.val_and, i4_post, i3_post, i2_post, i1_post, wordBit, wordsVal, i_post.symm,
    getElem!_pos words.val _ hl, Nat.shiftRight_eq_div_pow]
  exact Nat.and_one_is_mod _

/-- Three bits, the first most significant, joined with shifts and `|`. -/
theorem digit_or (a b c : Nat) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    (a <<< 2 % U32.size ||| b <<< 1 % U32.size) ||| c = 4 * a + 2 * b + c := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  all_goals obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  all_goals simp [U32.size_eq]

/-- A bit of the words is 0 or 1. -/
theorem wordBit_le (w : Nat → Nat) (b : Nat) : wordBit w b ≤ 1 := by
  unfold wordBit
  omega

/-- The closure of `wots::digits_from_words` reads the three bits of one digit. -/
theorem digits_from_words_closure_spec (c : Std.Array U32 5#usize) (chain : Usize)
    (hi : chain.val < 53) :
    wots.digits_from_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut c chain
      ⦃ v g => v.val = wordDigit (wordsVal c) chain.val ∧ g = c ⦄ := by
  unfold wots.digits_from_words.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
  simp only [global_simps]
  step*
  rw [i9_post, UScalar.val_or, i6_post, UScalar.val_or, i2_post, i5_post, i1_post, i4_post,
    i8_post, digit_or _ _ _ (wordBit_le _ _) (wordBit_le _ _) (wordBit_le _ _), wordDigit,
    show start.val = 1 + 3 * chain.val by omega, show i3.val = 2 + 3 * chain.val by omega,
    show i7.val = 3 + 3 * chain.val by omega]

/-- `wots::digits_from_words` reads the 53 digits from the words. -/
@[step]
theorem digits_from_words_spec (words : Std.Array U32 5#usize) :
    wots.digits_from_words words ⦃ ds =>
      ∀ c < 53, ds.val[c]!.val = wordDigit (wordsVal words) c ⦄ := by
  unfold wots.digits_from_words
  step with core.array.from_fn.spec_stateless_getElem!
    (post := fun j (v : U32) => v.val = wordDigit (wordsVal words) j)
  · intro i hi
    exact digits_from_words_closure_spec words i hi
  · have := ds_post c c_post
    simpa only [Std.Array.getElem!_Nat_eq] using this

/-! ## Big-endian words -/

/-- A low byte joined below a shifted value is their sum. -/
theorem or_mul (a b : Nat) (hb : b < 256) : b ||| a * 256 = a * 256 + b := by
  have h := Nat.shiftLeft_add_eq_or_of_lt (a := a) (b := b) (i := 8) (by omega)
  rw [Nat.shiftLeft_eq] at h
  rw [Nat.or_comm]
  exact h.symm

/-- The big-endian word of four bytes, as a number. -/
theorem fromBEBytes_toNat (b0 b1 b2 b3 : U8) :
    (BitVec.fromBEBytes [b0.bv, b1.bv, b2.bv, b3.bv]).toNat =
      b0.val * 2 ^ 24 + b1.val * 2 ^ 16 + b2.val * 2 ^ 8 + b3.val := by
  have h0 : b0.val < 256 := by scalar_tac
  have h1 : b1.val < 256 := by scalar_tac
  have h2 : b2.val < 256 := by scalar_tac
  have h3 : b3.val < 256 := by scalar_tac
  have e : (BitVec.fromBEBytes [b0.bv, b1.bv, b2.bv, b3.bv]).toNat =
      (BitVec.fromLEBytes [b3.bv, b2.bv, b1.bv, b0.bv]).toNat := by
    simp only [BitVec.fromBEBytes, BitVec.toNat_cast]
    rfl
  rw [e]
  simp only [BitVec.fromLEBytes, List.length_cons, List.length_nil, BitVec.toNat_or,
    BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, UScalar.bv_toNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  norm_num
  rw [Nat.mod_eq_of_lt (by omega : b0.val * 256 < 65536),
    Nat.mod_eq_of_lt (by omega : b1.val < 65536), or_mul _ _ h1,
    Nat.mod_eq_of_lt (by omega : (b0.val * 256 + b1.val) * 256 < 16777216),
    Nat.mod_eq_of_lt (by omega : b2.val < 16777216), or_mul _ _ h2,
    Nat.mod_eq_of_lt (by omega : ((b0.val * 256 + b1.val) * 256 + b2.val) * 256 < 4294967296),
    Nat.mod_eq_of_lt (by omega : b3.val < 4294967296), or_mul _ _ h3]
  omega

/-- Bit `r` of a big-endian word, read from the byte that holds it. -/
theorem be_word_bit (D : Nat → Nat) (hD : ∀ k, D k < 256) (r : Nat) (hr : r < 32) :
    (D 0 * 2 ^ 24 + D 1 * 2 ^ 16 + D 2 * 2 ^ 8 + D 3) / 2 ^ (31 - r) % 2 =
      D (r / 8) / 2 ^ (7 - r % 8) % 2 := by
  have h0 := hD 0
  have h1 := hD 1
  have h2 := hD 2
  have h3 := hD 3
  obtain ⟨f, rfl⟩ : ∃ f : Fin 32, f.val = r := ⟨⟨r, hr⟩, rfl⟩
  fin_cases f <;> simp <;> omega

/-- Bit `r` of a word, read from byte `r / 8` of its big-endian bytes. -/
theorem word_byte_bit (w r : Nat) (hr : r < 32) :
    w / 2 ^ (24 - 8 * (r / 8)) % 256 / 2 ^ (7 - r % 8) % 2 = w / 2 ^ (31 - r) % 2 := by
  obtain ⟨f, rfl⟩ : ∃ f : Fin 32, f.val = r := ⟨⟨r, hr⟩, rfl⟩
  fin_cases f <;> simp <;> omega

/-- The words hold the first 20 bytes of `data`, each word big-endian: each of the first 160 bits
of `data` is the bit of the words at the same position. -/
def WordsOf (words : Std.Array U32 5#usize) (data : Bytes) : Prop :=
  ∀ b < 160, bit data b = wordBit (wordsVal words) b

/-- Three bits as a number, the first most significant. -/
theorem bits_three (data : Bytes) (s : Nat) :
    bits data s 3 = 4 * bit data s + 2 * bit data (s + 1) + bit data (s + 2) := by
  rw [show (3 : Nat) = 0 + 1 + 1 + 1 from rfl, bits_succ, bits_succ, bits_succ, bits_zero]
  simp only [Nat.add_zero]
  omega

/-- A digit read from the words is the digit of the bytes. -/
theorem WordsOf.digit {words : Std.Array U32 5#usize} {data : Bytes} (h : WordsOf words data)
    (c : Nat) (hc : c < 53) : wordDigit (wordsVal words) c = bits data (1 + 3 * c) 3 := by
  rw [bits_three, h _ (by omega), h _ (by omega), h _ (by omega), wordDigit,
    show 1 + 3 * c + 1 = 2 + 3 * c by omega, show 1 + 3 * c + 2 = 3 + 3 * c by omega]

/-- The top bit of the first word is the leading bit of the bytes. -/
theorem WordsOf.leading {words : Std.Array U32 5#usize} {data : Bytes} (h : WordsOf words data) :
    words.val[0]!.val >>> 31 = bits data 0 1 := by
  have hb : (words.val[0]!).val < 2 ^ 32 := by scalar_tac
  rw [show (1 : Nat) = 0 + 1 from rfl, bits_succ, bits_zero, h 0 (by omega), wordBit, wordsVal,
    Nat.shiftRight_eq_div_pow]
  simp only [Nat.zero_div, Nat.zero_mod, Nat.sub_zero, Nat.mul_zero, Nat.zero_add]
  omega

/-- Five words built from the bytes of a digest, four bytes each, hold its first 20 bytes. -/
theorem wordsOf_digest (digest : Std.Array U8 32#usize) (words : Std.Array U32 5#usize)
    (h : ∀ j < 5, words.val[j]!.val = digest.val[4 * j]!.val * 2 ^ 24 +
      digest.val[4 * j + 1]!.val * 2 ^ 16 + digest.val[4 * j + 2]!.val * 2 ^ 8 +
      digest.val[4 * j + 3]!.val) : WordsOf words (ofArray digest) := by
  intro b hb
  have hlen : b / 8 < digest.to_slice.length := by simp; omega
  have hD : ∀ k, (fun k => (digest.val[4 * (b / 32) + k]!).val) k < 256 := fun k => by
    simp only; scalar_tac
  have e := be_word_bit (fun k => (digest.val[4 * (b / 32) + k]!).val) hD (b % 32) (by omega)
  simp only [Nat.add_zero] at e
  rw [← ofSlice_to_slice, bit_ofSlice _ _ hlen, wordBit, wordsVal, h _ (by omega), e,
    show 4 * (b / 32) + b % 32 / 8 = b / 8 by omega, show b % 32 % 8 = b % 8 by omega]
  simp only [Std.Array.val_to_slice]
  rw [getElem!_pos digest.val _ (by simpa using hlen)]

/-! ## One attempt -/

/-- The closure of `DigitSearch::try_counter` reads one big-endian word of the digest. -/
theorem try_counter_closure_spec (c : Std.Array U8 32#usize) (word : Usize)
    (hi : word.val < 5) :
    wots.DigitSearch.try_counter.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut c word
      ⦃ v g => v.val = c.val[4 * word.val]!.val * 2 ^ 24 +
        c.val[4 * word.val + 1]!.val * 2 ^ 16 + c.val[4 * word.val + 2]!.val * 2 ^ 8 +
        c.val[4 * word.val + 3]!.val ∧ g = c ⦄ := by
  unfold wots.DigitSearch.try_counter.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
  step*
  have hv : i8.val = (BitVec.fromBEBytes [i1.bv, i3.bv, i5.bv, i7.bv]).toNat := by
    have h8 := congrArg BitVec.toNat i8_post
    rw [BitVec.toNat_cast] at h8
    exact h8
  have g : ∀ k (h : k < c.val.length), c.val[k]! = c.val[k] := fun k h => getElem!_pos c.val k h
  rw [hv, fromBEBytes_toNat, g _ (by scalar_tac), g _ (by scalar_tac), g _ (by scalar_tac),
    g _ (by scalar_tac)]
  simp only [i1_post, i3_post, i5_post, i7_post, i2_post, i4_post, i6_post, i_post]

/-- `Prefixed::new` holds the concatenation of the parts. -/
@[step]
theorem Prefixed.new_spec (parts : Slice (Slice U8)) :
    primitive.Prefixed.new parts ⦃ p => ofList p = ofSlices parts.val ⦄ := by
  unfold primitive.Prefixed.new
  exact (WP.spec_ok _).mpr rfl

/-- `DigitSearch::new` holds the digit-hash input before the counter: the label, the public
seed, the address of the one-time key and the signed node. -/
@[step]
theorem DigitSearch.new_spec (seed : Std.Array U8 20#usize) (key : hash.Position) (p : Position)
    (hk : PosRel key p) (message : Std.Array U8 20#usize) :
    wots.DigitSearch.new seed key message ⦃ s =>
      ofList s = digitLabel ++ (node seed).toArray ++ p.digitHash.encode ++
        (node message).toArray ⦄ := by
  unfold wots.DigitSearch.new
  step*
  simp_all [ofSlices_cons, ofSlices_nil, wots_label, Position.digitHash, hk.leaf, addrType]

/-- `Prefixed::finish` is BLAKE2s-256 of the prefix followed by the suffix. -/
@[step]
theorem Prefixed.finish_spec (self : primitive.Prefixed) (suffix : Slice U8) :
    primitive.Prefixed.finish self suffix ⦃ d =>
      ofArray d = (Surface.Blake2.blake2s 32 #[] (ofList self ++ ofSlice suffix)).toArray ⦄ := by
  unfold primitive.Prefixed.finish
  simp

/-- `DigitSearch::try_counter` hashes the prefix with the counter and reads the digest as five
words: whether its leading bit is zero, the sum of its digits and the words. -/
@[step]
theorem DigitSearch.try_counter_spec (self : wots.DigitSearch) (counter : Std.Array U8 4#usize) :
    wots.DigitSearch.try_counter self counter ⦃ clear sum words =>
      WordsOf words (Surface.Blake2.blake2s 32 #[]
        (ofList self ++ ofArray counter)).toArray ∧
      clear = (bits (Surface.Blake2.blake2s 32 #[]
        (ofList self ++ ofArray counter)).toArray 0 1 == 0) ∧
      sum.val = ((List.range 53).map fun c => bits (Surface.Blake2.blake2s 32 #[]
        (ofList self ++ ofArray counter)).toArray (1 + 3 * c) 3).sum ⦄ := by
  unfold wots.DigitSearch.try_counter
  simp only [global_simps]
  step
  step
  step with core.array.from_fn.spec_stateless_getElem!
    (post := fun j (v : U32) => v.val = digest.val[4 * j]!.val * 2 ^ 24 +
      digest.val[4 * j + 1]!.val * 2 ^ 16 + digest.val[4 * j + 2]!.val * 2 ^ 8 +
      digest.val[4 * j + 3]!.val)
  · intro i hi
    exact try_counter_closure_spec digest i hi
  · step*
    have hdata : ofArray digest =
        (Surface.Blake2.blake2s 32 #[] (ofList self ++ ofArray counter)).toArray := by
      rw [digest_post, s_post, ofSlice_to_slice]
    have hw : WordsOf words (ofArray digest) := wordsOf_digest digest words fun j hj => by
      have := words_post j hj
      simpa only [Std.Array.getElem!_Nat_eq] using this
    rw [← hdata]
    refine ⟨hw, ?_, ?_⟩
    · have h31 : i2.val = bits (ofArray digest) 0 1 := by
        rw [i2_post, i1_post, i_post, ← hw.leading, getElem!_pos words.val 0 (by scalar_tac)]
      by_cases h0 : i2 = 0#u32
      · simp [h0, ← h31]
      · have : i2.val ≠ 0 := fun h => h0 (by scalar_tac)
        simp [h0, ← h31, this]
    · rw [i3_post]
      apply congrArg List.sum
      apply List.map_congr_left
      intro c hc
      exact hw.digit c (by simpa using hc)

/-! ## The search of the specification -/

/-- The 32-byte BLAKE2s digest of the digit hash for the counter `c`, as bytes. The digit hash G
is its first 20 bytes. -/
def digestOf (S : Node) (p : Position) (V : Node) (c : UInt32) : Bytes :=
  (digitDigest S p V (be32 c)).toArray

/-- The sum of the 53 digits read from a digest. -/
def digitSumOf (data : Bytes) : Nat := ((List.range 53).map fun i => bits data (1 + 3 * i) 3).sum

/-- The 53 digits read from a digest. -/
def digitsOf (data : Bytes) : Vector Nat 53 := Vector.ofFn fun i : Fin 53 => bits data (1 + 3 * i) 3

/-- One attempt of a search with the rule `acc`: the digits of the digit hash for the counter
`c`, if `acc` takes its leading bit and its digit sum. -/
def attemptWith (acc : Bool → Nat → Bool) (S : Node) (p : Position) (V : Node) (c : UInt32) :
    Id (Option (Vector Nat 53)) :=
  pure (if acc (bits (digestOf S p V c) 0 1 == 0) (digitSumOf (digestOf S p V c))
    then some (digitsOf (digestOf S p V c)) else none)

/-- The rule of an honest signer: the leading bit zero and the digit sum 232. -/
def honestRule (clear : Bool) (sum : Nat) : Bool := clear && sum == 232

/-- The attempt of the specification is the attempt with the honest rule. -/
theorem otsAttempt_eq (S : Node) (p : Position) (V : Node) :
    otsAttempt Hashes.blake2 S p V = attemptWith honestRule S p V := by
  funext c
  have hG := digitHash_eq S p V c
  have hb : ∀ start count, start + count ≤ 160 →
      bits (Id.run (digitHash Hashes.blake2 S p V c)).toArray start count =
        bits (digestOf S p V c) start count := fun start count h => by
    rw [hG]
    exact bits_first20 _ (by decide) _ _ h
  have hd : ∀ i < 53, digit (Id.run (digitHash Hashes.blake2 S p V c)) i =
      bits (digestOf S p V c) (1 + 3 * i) 3 := fun i hi =>
    hb (1 + 3 * i) 3 (by omega)
  have hsum : (digits (Id.run (digitHash Hashes.blake2 S p V c))).sum =
      digitSumOf (digestOf S p V c) := by
    rw [digits_sum, digitSumOf]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    exact hd i (by simpa using hi)
  have hds : digits (Id.run (digitHash Hashes.blake2 S p V c)) = digitsOf (digestOf S p V c) := by
    apply Vector.ext
    intro i hi
    simp only [digits, digitsOf, Vector.getElem_ofFn]
    exact hd i hi
  have hq : qualifies (Id.run (digitHash Hashes.blake2 S p V c)) =
      honestRule (bits (digestOf S p V c) 0 1 == 0) (digitSumOf (digestOf S p V c)) := by
    rw [qualifies, leadingBitZero, hsum, hb 0 1 (by omega)]
    rfl
  show Id.run (otsAttempt Hashes.blake2 S p V c) = Id.run (attemptWith honestRule S p V c)
  simp only [otsAttempt, attemptWith, Id.run_bind, Id.run_pure, hq, hds]

/-- One more counter of `searchFrom`: the attempt, then the search from the next counter. -/
theorem searchFrom_succ {α : Type} (attempt : UInt32 → Id (Option α)) (n : Nat) (c : UInt32) :
    Id.run (searchFrom attempt (n + 1) c) =
      match Id.run (attempt c) with
      | some r => some (c, r)
      | none => Id.run (searchFrom attempt n (c + 1)) := by
  simp only [searchFrom, Id.run_bind]
  cases h : Id.run (attempt c) <;> rfl

/-- A model that satisfies a postcondition returns a value that satisfies it. -/
theorem exists_ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-! ## The loop over counters -/

/-- The bytes of `u32::to_be_bytes` are `be32`. -/
theorem ofArray_to_be_bytes (x : U32) : ofArray (core.num.U32.to_be_bytes x) = be32 (u32 x) := by
  have h := core.num.U32.to_be_bytes.step_spec x
  simp only [lift, WP.spec_ok] at h
  rw [ofArray, h, be32_bytes]

/-- The next counter as a `UInt32`. -/
theorem u32_succ (c c1 : U32) (h : c1.val = c.val + 1) : u32 c1 = u32 c + 1 := by
  apply UInt32.toNat_inj.mp
  have h1 : c1.val < 2 ^ 32 := by scalar_tac
  have e1 : (1 : UInt32).toNat = 1 := rfl
  simp only [toNat_u32, UInt32.toNat_add, h, e1]
  omega

/-- `u32::MAX` is `2^32 - 1`. -/
theorem u32_max_val : core.num.U32.MAX.val = 4294967295 := by
  simp [core.num.U32.MAX, U32.rMax]

/-- One iteration of the loop of `wots::first_counter` at the counter `counter`, for a rule that
`accept` computes as `acc`. It tries the counter. If the rule takes it, the loop ends with the
counter and the words of its digit hash. Otherwise the loop continues with the next counter, or
panics at the last one. -/
theorem first_counter_body_spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (Bool × U32) Bool) (accept : T0) (acc : Bool → Nat → Bool)
    (hacc : ∀ clear sum, inst.call accept (clear, sum) ⦃ b => b = acc clear sum.val ⦄)
    (search : wots.DigitSearch) (S : Node) (p : Position) (V : Node)
    (hsearch : ofList search = digitLabel ++ S.toArray ++ p.digitHash.encode ++ V.toArray)
    (counter : U32) :
    ∃ words, WordsOf words (digestOf S p V (u32 counter)) ∧
      (Id.run (attemptWith acc S p V (u32 counter)) ≠ none →
        wots.first_counter_loop.body inst accept search counter = ok (done (counter, words))) ∧
      (Id.run (attemptWith acc S p V (u32 counter)) = none → counter.val < 4294967295 →
        ∃ c1 : U32, c1.val = counter.val + 1 ∧
          wots.first_counter_loop.body inst accept search counter = ok (cont c1)) ∧
      (Id.run (attemptWith acc S p V (u32 counter)) = none → ¬ counter.val < 4294967295 →
        wots.first_counter_loop.body inst accept search counter = fail .assertionFailure) := by
  obtain ⟨⟨clear, sum, words⟩, htry, hw, hclear, hsum⟩ :=
    exists_ok_of_spec (DigitSearch.try_counter_spec search (core.num.U32.to_be_bytes counter))
  have hdata : (Surface.Blake2.blake2s 32 #[]
      (ofList search ++ ofArray (core.num.U32.to_be_bytes counter))).toArray =
      digestOf S p V (u32 counter) := by
    rw [hsearch, ofArray_to_be_bytes]
    rfl
  rw [hdata] at hw hclear hsum
  obtain ⟨b, hcall, hb⟩ := exists_ok_of_spec (hacc clear sum)
  have hb' : b = acc (bits (digestOf S p V (u32 counter)) 0 1 == 0)
      (digitSumOf (digestOf S p V (u32 counter))) := by
    rw [hb, hclear, hsum]
    rfl
  refine ⟨words, hw, ?_, ?_, ?_⟩
  · intro hne
    have hbt : b = true := by
      rw [hb']
      by_contra hf
      simp [attemptWith, hf] at hne
    unfold wots.first_counter_loop.body
    simp [lift, htry, hcall, hbt, massert]
  · intro hnone hlt
    have hbf : b = false := by
      rw [hb']
      by_contra hf
      simp [attemptWith, hf] at hnone
    obtain ⟨c1, hadd, hc1⟩ := exists_ok_of_spec (U32.add_spec (x := counter) (y := 1#u32)
      (by scalar_tac))
    refine ⟨c1, by simpa using hc1, ?_⟩
    unfold wots.first_counter_loop.body
    have hmax : counter < core.num.U32.MAX := by
      have := u32_max_val
      scalar_tac
    simp [lift, htry, hcall, hbf, massert, hmax, hadd]
  · intro hnone hge
    have hbf : b = false := by
      rw [hb']
      by_contra hf
      simp [attemptWith, hf] at hnone
    unfold wots.first_counter_loop.body
    have hmax : ¬ counter < core.num.U32.MAX := by
      have := u32_max_val
      scalar_tac
    simp [lift, htry, hcall, hbf, massert, hmax]

/-- The loop of `wots::first_counter` runs one iteration, then continues or ends. -/
theorem first_counter_loop_unfold {T0 : Type}
    (inst : core.ops.function.Fn T0 (Bool × U32) Bool) (accept : T0)
    (search : wots.DigitSearch) (counter : U32) :
    wots.first_counter_loop inst accept search counter =
      (do
        let r ← wots.first_counter_loop.body inst accept search counter
        match r with
        | cont c1 => wots.first_counter_loop inst accept search c1
        | done x => ok x) := by
  unfold wots.first_counter_loop
  rw [loop]
  congr 1
  funext r
  cases r <;> rfl

/-- The loop of `wots::first_counter` from `counter`, with `n = 2^32 - counter` counters left, is
`searchFrom` with the same rule: it returns the counter that `searchFrom` finds, with the words
of its digit hash, and it panics when `searchFrom` finds none. -/
theorem first_counter_loop_spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (Bool × U32) Bool) (accept : T0) (acc : Bool → Nat → Bool)
    (hacc : ∀ clear sum, inst.call accept (clear, sum) ⦃ b => b = acc clear sum.val ⦄)
    (search : wots.DigitSearch) (S : Node) (p : Position) (V : Node)
    (hsearch : ofList search = digitLabel ++ S.toArray ++ p.digitHash.encode ++ V.toArray)
    (n : Nat) : ∀ counter : U32, n = 2 ^ 32 - counter.val →
    (∀ c ds, Id.run (searchFrom (attemptWith acc S p V) n (u32 counter)) = some (c, ds) →
      ∃ c' words, wots.first_counter_loop inst accept search counter = ok (c', words) ∧
        u32 c' = c ∧ WordsOf words (digestOf S p V c) ∧ ds = digitsOf (digestOf S p V c)) ∧
    (Id.run (searchFrom (attemptWith acc S p V) n (u32 counter)) = none →
      wots.first_counter_loop inst accept search counter = fail .assertionFailure) := by
  induction n with
  | zero =>
    intro counter hn
    exfalso
    scalar_tac
  | succ n ih =>
    intro counter hn
    obtain ⟨words, hw, hdone, hcont, hfail⟩ :=
      first_counter_body_spec inst accept acc hacc search S p V hsearch counter
    rw [searchFrom_succ, first_counter_loop_unfold]
    cases hat : Id.run (attemptWith acc S p V (u32 counter)) with
    | some r =>
      rw [hdone (by simp [hat])]
      refine ⟨?_, by simp⟩
      intro c ds h
      obtain ⟨rfl, rfl⟩ : u32 counter = c ∧ r = ds := by simpa using h
      refine ⟨counter, words, by simp, rfl, hw, ?_⟩
      simp only [attemptWith, Id.run_pure] at hat
      split at hat <;> simp_all
    | none =>
      by_cases hlt : counter.val < 4294967295
      · obtain ⟨c1, hc1, hbody⟩ := hcont hat hlt
        rw [hbody]
        have h := ih c1 (by scalar_tac)
        rw [u32_succ counter c1 hc1] at h
        simpa using h
      · rw [hfail hat hlt]
        have hn0 : n = 0 := by scalar_tac
        subst hn0
        simp [searchFrom]

/-- `wots::first_counter` is `searchFrom` over the counters 0 to 2^32 − 1 with the rule of
`accept`. -/
theorem first_counter_spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (Bool × U32) Bool) (accept : T0) (acc : Bool → Nat → Bool)
    (hacc : ∀ clear sum, inst.call accept (clear, sum) ⦃ b => b = acc clear sum.val ⦄)
    (seed : Std.Array U8 20#usize) (key : hash.Position) (p : Position) (hk : PosRel key p)
    (message : Std.Array U8 20#usize) :
    (∀ c ds, Id.run (searchFrom (attemptWith acc (node seed) p (node message)) (2 ^ 32) 0) =
        some (c, ds) →
      ∃ c' words, wots.first_counter inst seed key message accept = ok (c', words) ∧
        u32 c' = c ∧ WordsOf words (digestOf (node seed) p (node message) c) ∧
        ds = digitsOf (digestOf (node seed) p (node message) c)) ∧
    (Id.run (searchFrom (attemptWith acc (node seed) p (node message)) (2 ^ 32) 0) = none →
      wots.first_counter inst seed key message accept = fail .assertionFailure) := by
  obtain ⟨search, hnew, hsearch⟩ := exists_ok_of_spec (DigitSearch.new_spec seed key p hk message)
  have h := first_counter_loop_spec inst accept acc hacc search (node seed) p (node message)
    hsearch (2 ^ 32) 0#u32 (by simp)
  unfold wots.first_counter
  simpa [hnew] using h

/-- The closure of `wots::smallest_counter` is the rule of an honest signer. -/
theorem smallest_counter_closure_spec (clear : Bool) (sum : U32) :
    wots.smallest_counter.closure.Insts.CoreOpsFunctionFnPairBoolU32Bool.call () (clear, sum)
      ⦃ b => b = honestRule clear sum.val ⦄ := by
  unfold wots.smallest_counter.closure.Insts.CoreOpsFunctionFnPairBoolU32Bool.call
  simp only [global_simps]
  cases clear
  · simp [honestRule]
  · by_cases h : sum = 232#u32
    · simp [honestRule, h]
    · have : sum.val ≠ 232 := fun e => h (by scalar_tac)
      simp [honestRule, h, this]

/-- **OTS2 in Rust.** `wots::smallest_counter` computes `otsCounter`: the smallest qualifying
counter with its digits, and a panic when no counter qualifies. -/
theorem counter_refines : CounterRefines := by
  intro seed key message h
  have hk := posRel_positionOf key h
  obtain ⟨hsome, hnone⟩ := first_counter_spec
    wots.smallest_counter.closure.Insts.CoreOpsFunctionFnPairBoolU32Bool () honestRule
    smallest_counter_closure_spec seed key (positionOf key h) hk message
  have hspec : (otsCounter Hashes.blake2 (node seed) (positionOf key h) (node message)).run =
      Id.run (searchFrom (attemptWith honestRule (node seed) (positionOf key h) (node message))
        (2 ^ 32) 0) := by
    rw [otsCounter, smallestCounter, otsAttempt_eq]
  rw [hspec]
  cases hr : Id.run (searchFrom (attemptWith honestRule (node seed) (positionOf key h)
      (node message)) (2 ^ 32) 0) with
  | none =>
    simp only
    unfold wots.smallest_counter
    simp [hnone hr]
  | some x =>
    obtain ⟨c, ds⟩ := x
    obtain ⟨c', words, hfc, hc, hw, hds⟩ := hsome c ds hr
    obtain ⟨digits, hdw, hdp⟩ := exists_ok_of_spec (digits_from_words_spec words)
    simp only
    refine ⟨c', digits, ?_, hc, ?_⟩
    · unfold wots.smallest_counter
      simp [hfc, hdw]
    · apply List.ext_getElem
      · simp
      · intro i h1 h2
        have hi : i < 53 := by simpa using h1
        have hl : i < digits.val.length := by simpa using hi
        have e := hdp i hi
        rw [getElem!_pos digits.val i hl, hw.digit i hi] at e
        simp [hds, digitsOf, e]

/-! ## The digit sum of any five words -/

/-- Byte `k` of `be32 x`, as a number. -/
theorem be32_getElem (x : UInt32) (k : Nat) (hk : k < 4) :
    ((be32 x)[k]!).toNat = x.toNat / 2 ^ (24 - 8 * k) % 256 := by
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals simp [be32, Nat.shiftRight_eq_div_pow]

/-- The words hold the bytes of `wordsNode`. -/
theorem wordsOf_wordsNode (words : Std.Array U32 5#usize) :
    WordsOf words (wordsNode words).toArray := by
  intro b hb
  have h8 : b / 8 < 20 := by omega
  have hbyte : (wordsNode words).toArray.getD (b / 8) 0 =
      (be32 (u32 words.val[b / 32]!))[b % 32 / 8]! := by
    simp only [wordsNode, Array.getD_eq_getD_getElem?, Vector.getElem?_toArray,
      Vector.getElem?_ofFn, h8, ↓reduceDIte, Option.getD_some,
      show b / 8 / 4 = b / 32 by omega, show b / 8 % 4 = b % 32 / 8 by omega]
  rw [bit, hbyte, be32_getElem _ _ (by omega), toNat_u32, wordBit, wordsVal,
    show b % 8 = b % 32 % 8 by omega, word_byte_bit _ _ (by omega)]

/-- The digit sum and the digits that the counter search reads from five words are those of the
specification. -/
theorem digit_sum_refines : DigitSumRefines := by
  intro words
  have hw := wordsOf_wordsNode words
  have hd : ∀ i < 53, wordDigit (wordsVal words) i = digit (wordsNode words) i := fun i hi => by
    rw [hw.digit i hi]
    rfl
  constructor
  · obtain ⟨sum, hsum, hp⟩ := exists_ok_of_spec (sum_of_digits_spec words)
    refine ⟨sum, hsum, ?_⟩
    rw [hp, digits_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    exact hd i (by simpa using hi)
  · obtain ⟨ds, hds, hp⟩ := exists_ok_of_spec (digits_from_words_spec words)
    refine ⟨ds, hds, ?_⟩
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i < 53 := by simpa using h1
      have hl : i < ds.val.length := by simpa using hi
      have e := hp i hi
      rw [getElem!_pos ds.val i hl, hd i hi] at e
      simp [digits, e]

end Refinement
