-- Hand-written: the external functions of the boundary `src/primitive.rs` (BLAKE2 and the wipe
-- of a secret), which extract.sh leaves opaque. FunsExternal_Template.lean has the declarations they
-- replace. See ../README.md.
import Aeneas
import Extracted.Types
import Surface.Blake2
import Refinement.Bytes

/-!
# The BLAKE2 boundary: functions

Each function of `src/primitive.rs` is defined as the RFC 7693 function of `Surface.Blake2` on
the bytes that the Rust function hashes. These definitions are the trusted statement that
`src/primitive.rs` computes them.

A `Seeded` value stands for the BLAKE2s-256 and BLAKE2b-512 states after one compression of the
public seed padded with zero bytes to one block (64 bytes for BLAKE2s, 128 for BLAKE2b). `short`
and `long` continue those states with one more input and finalize. Their definitions are the
one-shot hash of the padded seed block followed by that input. The two agree because the input
is nonempty, so the seed block is not the last block (RFC 7693 section 3.3).

A `Prefixed` value stands for the BLAKE2s-256 state after a prefix: `new` absorbs the prefix and
`finish` continues a copy of the state with a suffix and finalizes. The definition of `finish` is
the one-shot hash of the prefix followed by the suffix, which an incremental hash computes for
every split of its input.

`keyed_blake2b_512` is BLAKE2b-512 with a 20-byte key (RFC 7693 section 2.5). The Rust function
compresses the key block before the message. The two agree because the message is nonempty: it
starts with the 20-byte seed.

A `KeyedPrefix` value stands for the keyed BLAKE2b-512 state after the seed and a prefix: `new`
absorbs them and `finish` continues a copy of the state with a suffix and finalizes. The
definition of `finish` is keyed BLAKE2b-512 of the seed, the prefix and the suffix.

`keyed_blake2b_512_into` is BLAKE2b-512 with a 40-byte key, of a label followed by parts, which
the Rust function writes into the caller's `tag`. It compresses the key block before the message,
which is keyed BLAKE2b because the message starts with the label, and it asserts that the label is
not empty: the definition fails with an assertion for an empty label. The output does not depend
on the content of `tag`.

`wipe` overwrites a byte array with zero bytes, with writes that the compiler keeps (`zeroize`).
The definition is the zero array.

The `Drop` impl of `SigningKey` is also opaque in the extraction (`extract.sh`), and no extracted
function calls it, so this file does not define it.
-/

namespace zpq_blake2_160

open Aeneas.Std (U8 Usize Slice Result)
open Refinement.Bytes
open Surface.Blake2 (blake2s blake2b)

/-- The public seed followed by zero bytes, `len` bytes in all. -/
def primitive.Seeded.block (seed : primitive.Seeded) (len : Nat) : Array UInt8 :=
  ofArray (n := 20#usize) seed ++ Array.replicate (len - 20) 0

/-- [zpq_blake2_160::primitive::{zpq_blake2_160::primitive::Seeded}::new]: the states after the
padded seed block. -/
def primitive.Seeded.new (pk_seed : Aeneas.Std.Array U8 20#usize) : Result primitive.Seeded :=
  .ok pk_seed

/-- [zpq_blake2_160::primitive::{zpq_blake2_160::primitive::Seeded}::short]: BLAKE2s-256 of the
64-byte padded seed block, `address` and the nodes. -/
def primitive.Seeded.short {K : Usize} (self : primitive.Seeded)
    (address : Aeneas.Std.Array U8 22#usize)
    (nodes : Aeneas.Std.Array (Aeneas.Std.Array U8 20#usize) K) :
    Result (Aeneas.Std.Array U8 32#usize) :=
  .ok (toArray (blake2s 32 #[] (self.block 64 ++ ofArray address ++ ofArrays nodes.val))
    (by simp))

/-- [zpq_blake2_160::primitive::{zpq_blake2_160::primitive::Seeded}::long]: BLAKE2b-512 of the
128-byte padded seed block, `address` and the nodes. -/
def primitive.Seeded.long (self : primitive.Seeded) (address : Aeneas.Std.Array U8 22#usize)
    (nodes : Slice (Aeneas.Std.Array U8 20#usize)) : Result (Aeneas.Std.Array U8 64#usize) :=
  .ok (toArray (blake2b 64 #[] (self.block 128 ++ ofArray address ++ ofArrays nodes.val))
    (by simp))

/-- [zpq_blake2_160::primitive::blake2b_512]: BLAKE2b-512 of the concatenation of `parts`. -/
def primitive.blake2b_512 (parts : Slice (Slice U8)) : Result (Aeneas.Std.Array U8 64#usize) :=
  .ok (toArray (blake2b 64 #[] (ofSlices parts.val)) (by simp))

/-- [zpq_blake2_160::primitive::blake2s_256]: BLAKE2s-256 of the concatenation of `parts`. -/
def primitive.blake2s_256 (parts : Slice (Slice U8)) : Result (Aeneas.Std.Array U8 32#usize) :=
  .ok (toArray (blake2s 32 #[] (ofSlices parts.val)) (by simp))

/-- [zpq_blake2_160::primitive::{zpq_blake2_160::primitive::Prefixed}::new]: the state after the
concatenation of `parts`. -/
def primitive.Prefixed.new (parts : Slice (Slice U8)) : Result primitive.Prefixed :=
  .ok (parts.val.flatMap Slice.val)

/-- [zpq_blake2_160::primitive::{zpq_blake2_160::primitive::Prefixed}::finish]: BLAKE2s-256 of
the prefix followed by `suffix`. -/
def primitive.Prefixed.finish (self : primitive.Prefixed) (suffix : Slice U8) :
    Result (Aeneas.Std.Array U8 32#usize) :=
  .ok (toArray (blake2s 32 #[] (ofList self ++ ofSlice suffix)) (by simp))

/-- [zpq_blake2_160::primitive::keyed_blake2b_512]: BLAKE2b-512 with the 20-byte `key`, of `seed`
followed by the concatenation of `parts`. -/
def primitive.keyed_blake2b_512 (key seed : Aeneas.Std.Array U8 20#usize)
    (parts : Slice (Slice U8)) : Result (Aeneas.Std.Array U8 64#usize) :=
  .ok (toArray (blake2b 64 (ofArray key) (ofArray seed ++ ofSlices parts.val)) (by simp))

/-- [zpq_blake2_160::primitive::{zpq_blake2_160::primitive::KeyedPrefix}::new]: the state keyed
with `key` after `seed` and the concatenation of `parts`. -/
def primitive.KeyedPrefix.new (key seed : Aeneas.Std.Array U8 20#usize)
    (parts : Slice (Slice U8)) : Result primitive.KeyedPrefix :=
  .ok (key, seed.val ++ parts.val.flatMap Slice.val)

/-- [zpq_blake2_160::primitive::{zpq_blake2_160::primitive::KeyedPrefix}::finish]: BLAKE2b-512
with the key, of the seed and the prefix followed by `suffix`. -/
def primitive.KeyedPrefix.finish (self : primitive.KeyedPrefix) (suffix : Slice U8) :
    Result (Aeneas.Std.Array U8 64#usize) :=
  .ok (toArray (blake2b 64 (ofArray self.1) (ofList self.2 ++ ofSlice suffix)) (by simp))

/-- [zpq_blake2_160::primitive::keyed_blake2b_512_into]: BLAKE2b-512 with the 40-byte `key`, of
`label` followed by the concatenation of `parts`, written to `tag`. The Rust function asserts that
`label` is not empty. -/
def primitive.keyed_blake2b_512_into (key : Aeneas.Std.Array U8 40#usize) (label : Slice U8)
    (parts : Slice (Slice U8)) (_tag : Aeneas.Std.Array U8 64#usize) :
    Result (Aeneas.Std.Array U8 64#usize) :=
  if label.length = 0 then .fail .assertionFailure
  else .ok (toArray (blake2b 64 (ofArray key) (ofSlice label ++ ofSlices parts.val)) (by simp))

/-- [zpq_blake2_160::primitive::wipe]: zero bytes in place of `secret`. -/
def primitive.wipe {L : Usize} (_secret : Aeneas.Std.Array U8 L) :
    Result (Aeneas.Std.Array U8 L) :=
  .ok (Aeneas.Std.Array.repeat L 0#u8)

end zpq_blake2_160
