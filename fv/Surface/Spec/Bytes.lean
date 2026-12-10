/-!
# Bytes

Byte strings, big-endian words and bit extraction.

Plan: `fv/plans/layout.md`.

The notation of spec section 3: `||` is `++` on `Bytes`, `be32` and `first20` are the functions
below, and bits are read most significant first within each byte.
-/

namespace Surface.Spec

/-- A byte string. -/
abbrev Bytes := Array UInt8

/-- Twenty bytes: a tree node, a seed, a secret or a randomizer (spec section 2). -/
abbrev Node := Vector UInt8 20

/-- Sixty-four bytes: a BLAKE2b-512 digest. The first digest stage I, the message digest D and
the parameter hash are of this type. -/
abbrev Digest512 := Vector UInt8 64

/-- `n` zero bytes. -/
def zeros (n : Nat) : Bytes := Array.replicate n 0

/-- The bytes of an ASCII label, without a terminator (spec section 2). -/
def ascii (label : String) : Bytes := label.toUTF8.data

/-- `be32(x)`: `x` as four big-endian bytes (spec section 3). -/
def be32 (x : UInt32) : Bytes :=
  #[(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]

/-- `x` as eight big-endian bytes. -/
def be64 (x : UInt64) : Bytes :=
  #[(x >>> 56).toUInt8, (x >>> 48).toUInt8, (x >>> 40).toUInt8, (x >>> 32).toUInt8,
    (x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]

/-- The nodes of `nodes` concatenated in order. -/
def concatNodes (nodes : Array Node) : Bytes := nodes.flatMap (·.toArray)

/-- `first20`: the first 20 bytes of a 64-byte digest (spec section 3). -/
def first20 (digest : Digest512) : Node := Vector.ofFn fun i => digest[i]

/-- Bit `i` of `data`, where bit 0 is the most significant bit of byte 0 (spec section 3). Bits
past the end of `data` are zero. -/
def bit (data : Bytes) (i : Nat) : Nat := (data.getD (i / 8) 0).toNat / 2 ^ (7 - i % 8) % 2

/-- Bits `[start, start + count)` of `data` as a number, the first bit most significant. -/
def bits (data : Bytes) (start count : Nat) : Nat :=
  (List.range count).foldl (fun value i => 2 * value + bit data (start + i)) 0

/-- The 20 bytes of `data` from byte offset `offset`. Bytes past the end of `data` are zero. -/
def nodeAt (data : Bytes) (offset : Nat) : Node := Vector.ofFn fun i => data.getD (offset + i) 0

/-- The big-endian 32-bit word in the four bytes of `data` from byte offset `offset`. -/
def be32At (data : Bytes) (offset : Nat) : UInt32 := (bits data (8 * offset) 32).toUInt32

end Surface.Spec
