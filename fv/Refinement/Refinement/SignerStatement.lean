import Extracted.Funs
import Refinement.Bytes
import Refinement.Values
import Surface.Spec.Sign

/-!
# Statements of the signer refinement

Plan: `fv/plans/rust-refinement.md`, signer invariants (RB-SIGN).

This file holds statements only. They are about the Lean model of the Rust signer that Aeneas
generates (`Extracted/Funs.lean`) and the signer of the specification, `Surface/Spec/Sign.lean`,
with the primitives `Hashes.blake2`.

- `CounterRefines` (OTS2): `wots::smallest_counter` computes `otsCounter`.
  `Refinement/Search.lean` proves it as `counter_refines`.
- `DigitSumRefines`: `wots::sum_of_digits` and `wots::digits_from_words` compute the digit sum
  and the digits of the specification. `Refinement/Search.lean` proves it as
  `digit_sum_refines`.

A model returns `ok v`, `fail e` (a panic or an arithmetic overflow) or `div` (divergence).
`node`, `u32` and `positionOf` (`Refinement/Values.lean`) read a Rust node, word and position as
values of the specification.
-/

namespace Refinement

open Aeneas.Std (U8 U32 Usize Result Error)
open Refinement.Bytes
open Surface.Spec
open zpq_blake2_160

/-! ## The counter of a one-time signature -/

/-- The Rust search for the counter of a one-time signature computes the search of the
specification, for every public seed, every position with a layer below 3 and every signed node.

`zpq_blake2_160.wots.smallest_counter` is the Lean model of `wots::smallest_counter` in
`src/wots.rs`, which the signer calls once for each layer of a signature. `otsCounter` is the
smallest-counter search of spec section 5 over the counters 0 to 2^32 − 1.

- If the specification finds the counter `c` with the digits `ds`, the Rust function returns that
  counter and those 53 digits.
- If the specification's search is exhausted, the Rust function panics: the model is the failed
  `assert!(counter < u32::MAX, "one-time counter exhausted")`.

In both cases the Rust function neither overflows nor diverges. -/
def CounterRefines : Prop :=
  ∀ (seed : Aeneas.Std.Array U8 20#usize) (key : hash.Position)
    (message : Aeneas.Std.Array U8 20#usize) (h : key.layer.val < 3),
    match (otsCounter Hashes.blake2 (node seed) (positionOf key h) (node message)).run with
    | some (c, ds) =>
      ∃ counter digits, wots.smallest_counter seed key message = Result.ok (counter, digits) ∧
        u32 counter = c ∧ digits.val.map (·.val) = ds.toList
    | none => wots.smallest_counter seed key message = Result.fail Error.assertionFailure

/-! ## The digit sum from masks and population counts -/

/-- The 20 bytes that five Rust words hold, each word big-endian: bytes `4i` to `4i + 3` are
`be32` of word `i`. -/
def wordsNode (words : Aeneas.Std.Array U32 5#usize) : Node :=
  Vector.ofFn fun i : Fin 20 => (be32 (u32 words.val[i.val / 4]!))[i.val % 4]!

/-- The digit sum and the digits that the counter search reads from five words are those of the
specification, for every value of the words.

`zpq_blake2_160.wots.sum_of_digits` is the Lean model of `wots::sum_of_digits` in `src/wots.rs`,
which adds the digits as a weighted count of the set bits under three masks, with the population
count `wots::count_ones`. `zpq_blake2_160.wots.digits_from_words` is the model of
`wots::digits_from_words`. `digits` are the 53 three-bit digits of a digit hash (spec section 3),
here of the 20 bytes `wordsNode words`. -/
def DigitSumRefines : Prop :=
  ∀ words : Aeneas.Std.Array U32 5#usize,
    (∃ sum, wots.sum_of_digits words = Result.ok sum ∧
      sum.val = (digits (wordsNode words)).sum) ∧
    (∃ ds, wots.digits_from_words words = Result.ok ds ∧
      ds.val.map (·.val) = (digits (wordsNode words)).toList)

end Refinement
