-- Hand-written: the external type of the BLAKE2 boundary `src/primitive.rs`, which extract.sh
-- leaves opaque. TypesExternal_Template.lean is the declaration it replaces. See ../README.md.
import Aeneas

/-! # The BLAKE2 boundary: types -/

namespace zpq_blake2_160

open Aeneas.Std (U8)

/-- [zpq_blake2_160::primitive::Seeded]: the BLAKE2s-256 and BLAKE2b-512 states after the public
seed padded to one block. Both states are functions of the seed, so the seed represents them. -/
def primitive.Seeded : Type := Aeneas.Std.Array U8 20#usize

end zpq_blake2_160
