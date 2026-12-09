import Aeneas

/-!
# Population count

`wots::count_ones` in `src/wots.rs` counts the set bits of a `u32` by the steps that
`u32::count_ones` compiles to on targets without a population-count instruction: two-bit, four-bit
and eight-bit partial sums, then one multiplication that adds the four bytes. This file proves
that these steps, on natural numbers below `2^32`, give the number of set bits (`swar_eq`).

The proof splits a word into its four bytes. Each of the first three steps acts on every byte
separately (`shiftAnd_split`, `and_split`), and the claim for one byte is checked on its 256
values. No lemma mentions an extracted function.
-/

namespace Refinement.Popcount

/-- The number of set bits among bits `0` to `n - 1` of `x`. -/
def pop (n x : Nat) : Nat := ((List.range n).map fun j => x / 2 ^ j % 2).sum

/-- The steps of `wots::count_ones` on a natural number. -/
def swar (x : Nat) : Nat :=
  let x1 := x - ((x >>> 1) &&& 0x55555555)
  let x2 := (x1 &&& 0x33333333) + ((x1 >>> 2) &&& 0x33333333)
  let x3 := (x2 + (x2 >>> 4)) &&& 0x0f0f0f0f
  ((x3 * 0x01010101) % 2 ^ 32) >>> 24

/-- The four bytes `b0`, `b1`, `b2`, `b3` as a word, `b0` least significant. -/
def word (b0 b1 b2 b3 : Nat) : Nat := b0 + 2 ^ 8 * (b1 + 2 ^ 8 * (b2 + 2 ^ 8 * b3))

/-! ## Bits -/

/-- A bit as a number is the bit as a truth value. -/
theorem div_mod_two (x j : Nat) : x / 2 ^ j % 2 = (x.testBit j).toNat := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with h | h <;> simp [h]

/-- Among `n` bits at most `n` are set. -/
theorem pop_le (n x : Nat) : pop n x ≤ n := by
  induction n with
  | zero => simp [pop]
  | succ n ih =>
    have h : pop (n + 1) x = pop n x + x / 2 ^ n % 2 := by
      simp [pop, List.range_succ]
    omega

/-- `and` acts separately on the low `t` bits and on the rest. -/
theorem and_split (t u m v w : Nat) (hu : u < 2 ^ t) (hm : m < 2 ^ t) :
    (u + 2 ^ t * v) &&& (m + 2 ^ t * w) = (u &&& m) + 2 ^ t * (v &&& w) := by
  have h3 : u &&& m < 2 ^ t := Nat.and_lt_two_pow _ hm
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.add_comm u, Nat.add_comm m, Nat.add_comm (u &&& m),
    Nat.testBit_two_pow_mul_add _ hu, Nat.testBit_two_pow_mul_add _ hm,
    Nat.testBit_two_pow_mul_add _ h3]
  split <;> simp [Nat.testBit_and]

/-- A mask below `2^t` reads only the low `t` bits. -/
theorem and_low (t u m v : Nat) (hu : u < 2 ^ t) (hm : m < 2 ^ t) :
    (u + 2 ^ t * v) &&& m = u &&& m := by
  have := and_split t u m v 0 hu hm
  simpa using this

/-- The set bits of a byte followed by more bits. -/
theorem pop_split (n a r : Nat) (ha : a < 2 ^ 8) :
    pop (8 + n) (a + 2 ^ 8 * r) = pop 8 a + pop n r := by
  simp only [pop, List.range_add, List.map_append, List.sum_append, List.map_map]
  congr 1
  · apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    have hj' : j < 8 := by simpa using hj
    rw [div_mod_two, div_mod_two, Nat.add_comm, Nat.testBit_two_pow_mul_add _ ha, ite_eq_left hj']
  · apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    simp only [Function.comp]
    rw [div_mod_two, div_mod_two, Nat.add_comm a, Nat.testBit_two_pow_mul_add _ ha,
      ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- The set bits of a word are the set bits of its four bytes. -/
theorem pop_word (b0 b1 b2 b3 : Nat) (h0 : b0 < 2 ^ 8) (h1 : b1 < 2 ^ 8) (h2 : b2 < 2 ^ 8) :
    pop 32 (word b0 b1 b2 b3) = pop 8 b0 + pop 8 b1 + pop 8 b2 + pop 8 b3 := by
  unfold word
  rw [show (32 : Nat) = 8 + 24 from rfl, pop_split _ _ _ h0, show (24 : Nat) = 8 + 16 from rfl,
    pop_split _ _ _ h1, show (16 : Nat) = 8 + 8 from rfl, pop_split _ _ _ h2]
  omega

/-! ## One byte -/

/-- The first three steps of `swar` on one byte. -/
def byteSteps (b : Nat) : Nat × Nat × Nat :=
  let c := b - ((b >>> 1) &&& 0x55)
  let d := (c &&& 0x33) + ((c >>> 2) &&& 0x33)
  (c, d, (d + (d >>> 4)) &&& 0x0f)

/-- On every byte the steps give its number of set bits, and no intermediate value leaves its
two-bit or four-bit field. -/
theorem byteSteps_spec (b : Nat) (hb : b < 2 ^ 8) :
    (b >>> 1) &&& 0x55 ≤ b ∧ (byteSteps b).1 < 2 ^ 8 ∧ (byteSteps b).2.1 % 16 ≤ 4 ∧
      (byteSteps b).2.1 / 16 ≤ 4 ∧ (byteSteps b).2.2 = pop 8 b := by
  have h : ∀ b < 256, (b >>> 1) &&& 0x55 ≤ b ∧ (byteSteps b).1 < 2 ^ 8 ∧
      (byteSteps b).2.1 % 16 ≤ 4 ∧ (byteSteps b).2.1 / 16 ≤ 4 ∧ (byteSteps b).2.2 = pop 8 b := by
    decide +kernel
  exact h b hb

/-- A byte has at most eight set bits. -/
theorem pop_byte_le (b : Nat) : pop 8 b ≤ 8 := by
  simp only [pop, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil]
  omega

/-! ## Four bytes -/

/-- A right shift by `k` followed by a mask acts on a byte and on the bits above it separately,
when the mask of the byte leaves out its top `k` bits. Stated for the shifts 1, 2 and 4. -/
theorem shiftAnd_split (k : Nat) (hk : k = 1 ∨ k = 2 ∨ k = 4) (a r m mr : Nat) (ha : a < 2 ^ 8)
    (hm : m < 2 ^ (8 - k)) :
    ((a + 2 ^ 8 * r) >>> k) &&& (m + 2 ^ 8 * mr) = ((a >>> k) &&& m) + 2 ^ 8 * ((r >>> k) &&& mr) := by
  have e : (a + 2 ^ 8 * r) >>> k = (a >>> k + 2 ^ (8 - k) * (r % 2 ^ k)) + 2 ^ 8 * (r >>> k) := by
    rcases hk with rfl | rfl | rfl <;> simp only [Nat.shiftRight_eq_div_pow] <;> omega
  have hu : a >>> k + 2 ^ (8 - k) * (r % 2 ^ k) < 2 ^ 8 := by
    rcases hk with rfl | rfl | rfl <;> simp only [Nat.shiftRight_eq_div_pow] <;> omega
  have hm' : m < 2 ^ 8 := by
    rcases hk with rfl | rfl | rfl <;> omega
  have ha' : a >>> k < 2 ^ (8 - k) := by
    rcases hk with rfl | rfl | rfl <;> simp only [Nat.shiftRight_eq_div_pow] <;> omega
  rw [e, and_split 8 _ _ _ _ hu hm', and_low (8 - k) _ _ _ ha' hm]

/-- A right shift by `k` followed by a mask that repeats the byte `m`, on a word. -/
theorem shiftAnd_word (k : Nat) (hk : k = 1 ∨ k = 2 ∨ k = 4) (m b0 b1 b2 b3 : Nat)
    (hm : m < 2 ^ (8 - k)) (h0 : b0 < 2 ^ 8) (h1 : b1 < 2 ^ 8) (h2 : b2 < 2 ^ 8) :
    (word b0 b1 b2 b3 >>> k) &&& word m m m m =
      word ((b0 >>> k) &&& m) ((b1 >>> k) &&& m) ((b2 >>> k) &&& m) ((b3 >>> k) &&& m) := by
  unfold word
  rw [shiftAnd_split k hk _ _ _ _ h0 hm, shiftAnd_split k hk _ _ _ _ h1 hm,
    shiftAnd_split k hk _ _ _ _ h2 hm]

/-- A mask that repeats the byte `m`, on a word. -/
theorem and_word (m b0 b1 b2 b3 : Nat) (hm : m < 2 ^ 8) (h0 : b0 < 2 ^ 8) (h1 : b1 < 2 ^ 8)
    (h2 : b2 < 2 ^ 8) :
    word b0 b1 b2 b3 &&& word m m m m = word (b0 &&& m) (b1 &&& m) (b2 &&& m) (b3 &&& m) := by
  unfold word
  rw [and_split 8 _ _ _ _ h0 hm, and_split 8 _ _ _ _ h1 hm, and_split 8 _ _ _ _ h2 hm]

/-- The third step on a word whose bytes have both four-bit fields at most 4: the sum with the
shifted word, then the mask of the low four bits of every byte. -/
theorem addShift_word (d0 d1 d2 d3 : Nat) (l0 : d0 % 16 ≤ 4) (u0 : d0 / 16 ≤ 4)
    (l1 : d1 % 16 ≤ 4) (u1 : d1 / 16 ≤ 4) (l2 : d2 % 16 ≤ 4) (u2 : d2 / 16 ≤ 4)
    (l3 : d3 % 16 ≤ 4) :
    (word d0 d1 d2 d3 + (word d0 d1 d2 d3 >>> 4)) &&& word 0x0f 0x0f 0x0f 0x0f =
      word ((d0 + (d0 >>> 4)) &&& 0x0f) ((d1 + (d1 >>> 4)) &&& 0x0f) ((d2 + (d2 >>> 4)) &&& 0x0f)
        ((d3 + (d3 >>> 4)) &&& 0x0f) := by
  have m15 : ∀ x : Nat, x &&& 0x0f = x % 16 := fun x => Nat.and_two_pow_sub_one_eq_mod x 4
  have e : word d0 d1 d2 d3 + (word d0 d1 d2 d3 >>> 4) =
      word (d0 + d0 / 16 + 16 * (d1 % 16)) (d1 + d1 / 16 + 16 * (d2 % 16))
        (d2 + d2 / 16 + 16 * (d3 % 16)) (d3 + d3 / 16) := by
    simp only [word, Nat.shiftRight_eq_div_pow]
    omega
  rw [e]
  unfold word
  rw [and_split 8 _ _ _ _ (by omega) (by decide), and_split 8 _ _ _ _ (by omega) (by decide),
    and_split 8 _ _ _ _ (by omega) (by decide)]
  simp only [m15, Nat.shiftRight_eq_div_pow]
  omega

/-- The last step: the product with `0x01010101` holds the sum of the four bytes in its top
byte, when every byte is at most 8. -/
theorem mulTop_word (e0 e1 e2 e3 : Nat) (h0 : e0 ≤ 8) (h1 : e1 ≤ 8) (h2 : e2 ≤ 8) (h3 : e3 ≤ 8) :
    ((word e0 e1 e2 e3 * 0x01010101) % 2 ^ 32) >>> 24 = e0 + e1 + e2 + e3 := by
  have e : word e0 e1 e2 e3 * 0x01010101 =
      (e0 + 256 * (e0 + e1) + 65536 * (e0 + e1 + e2) + 16777216 * (e0 + e1 + e2 + e3)) +
        2 ^ 32 * (e1 + e2 + e3 + 256 * (e2 + e3) + 65536 * e3) := by
    simp only [word]
    omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  omega

/-- The steps of `wots::count_ones` count the set bits of a word. -/
theorem swar_word (b0 b1 b2 b3 : Nat) (h0 : b0 < 2 ^ 8) (h1 : b1 < 2 ^ 8) (h2 : b2 < 2 ^ 8)
    (h3 : b3 < 2 ^ 8) : swar (word b0 b1 b2 b3) = pop 32 (word b0 b1 b2 b3) := by
  obtain ⟨a0, c0, l0, u0, p0⟩ := byteSteps_spec b0 h0
  obtain ⟨a1, c1, l1, u1, p1⟩ := byteSteps_spec b1 h1
  obtain ⟨a2, c2, l2, u2, p2⟩ := byteSteps_spec b2 h2
  obtain ⟨a3, c3, l3, u3, p3⟩ := byteSteps_spec b3 h3
  have q0 := pop_byte_le b0
  have q1 := pop_byte_le b1
  have q2 := pop_byte_le b2
  have q3 := pop_byte_le b3
  simp only [byteSteps] at c0 c1 c2 c3 l0 l1 l2 l3 u0 u1 u2 u3 p0 p1 p2 p3
  have s1 : word b0 b1 b2 b3 - ((word b0 b1 b2 b3 >>> 1) &&& 0x55555555) =
      word (b0 - ((b0 >>> 1) &&& 0x55)) (b1 - ((b1 >>> 1) &&& 0x55))
        (b2 - ((b2 >>> 1) &&& 0x55)) (b3 - ((b3 >>> 1) &&& 0x55)) := by
    rw [show (0x55555555 : Nat) = word 0x55 0x55 0x55 0x55 from rfl,
      shiftAnd_word 1 (Or.inl rfl) _ _ _ _ _ (by decide) h0 h1 h2]
    simp only [word]
    omega
  rw [pop_word _ _ _ _ h0 h1 h2, ← p0, ← p1, ← p2, ← p3]
  unfold swar
  simp only []
  rw [s1, show (0x33333333 : Nat) = word 0x33 0x33 0x33 0x33 from rfl,
    and_word _ _ _ _ _ (by decide) c0 c1 c2,
    shiftAnd_word 2 (Or.inr (Or.inl rfl)) _ _ _ _ _ (by decide) c0 c1 c2,
    show ∀ x0 x1 x2 x3 y0 y1 y2 y3 : Nat, word x0 x1 x2 x3 + word y0 y1 y2 y3 =
      word (x0 + y0) (x1 + y1) (x2 + y2) (x3 + y3) from by intros; simp only [word]; omega,
    show (0x0f0f0f0f : Nat) = word 0x0f 0x0f 0x0f 0x0f from rfl,
    addShift_word _ _ _ _ l0 u0 l1 u1 l2 u2 l3]
  rw [p0, p1, p2, p3, mulTop_word _ _ _ _ q0 q1 q2 q3]

/-- A number below `2^32` is the word of its four bytes. -/
theorem word_bytes (x : Nat) (hx : x < 2 ^ 32) :
    x = word (x % 256) (x / 256 % 256) (x / 65536 % 256) (x / 16777216) := by
  simp only [word]
  omega

/-- The steps of `wots::count_ones` count the set bits of a number below `2^32`. -/
theorem swar_eq (x : Nat) (hx : x < 2 ^ 32) : swar x = pop 32 x := by
  rw [word_bytes x hx]
  exact swar_word _ _ _ _ (by omega) (by omega) (by omega) (by omega)

/-- The set bits under a mask: bit `j` counts when it is set in the word and in the mask. -/
theorem pop_and (n x m : Nat) :
    pop n (x &&& m) = ((List.range n).map fun j => (x / 2 ^ j % 2) * (m / 2 ^ j % 2)).sum := by
  unfold pop
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  rw [div_mod_two, div_mod_two, div_mod_two, Nat.testBit_and]
  cases x.testBit j <;> cases m.testBit j <;> rfl

end Refinement.Popcount
