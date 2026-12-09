-- Hand-written: the external types of the BLAKE2 boundary `src/primitive.rs`, which extract.sh
-- leaves opaque. TypesExternal_Template.lean has the declarations they replace. See ../README.md.
import Aeneas

/-! # The BLAKE2 boundary: types -/

namespace zpq_blake2_160

open Aeneas.Std (U8)

/-- [zpq_blake2_160::primitive::Seeded]: the BLAKE2s-256 and BLAKE2b-512 states after the public
seed padded to one block. Both states are functions of the seed, so the seed represents them. -/
def primitive.Seeded : Type := Aeneas.Std.Array U8 20#usize

/-- [zpq_blake2_160::primitive::Prefixed]: a BLAKE2s-256 state that has absorbed a prefix. The
state is a function of the prefix, so the bytes of the prefix represent it. -/
def primitive.Prefixed : Type := List U8

/-- [zpq_blake2_160::primitive::KeyedPrefix]: a BLAKE2b-512 state keyed with a 20-byte key that
has absorbed a prefix. The state is a function of the key and the prefix, so the key and the bytes
of the prefix represent it. -/
def primitive.KeyedPrefix : Type := Aeneas.Std.Array U8 20#usize × List U8

end zpq_blake2_160
