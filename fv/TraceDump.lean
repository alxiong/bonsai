import Surface.Spec.Concrete

/-!
# Hash-call dump

Executable that prints every hash call that key generation and signing make, in call order, for
the differential address check A4.

Plan: `fv/plans/address-uniqueness.md` (A4).

Usage: `tracedump [--stream] MODE K S OP...`

- `MODE` is `regular` or `custody`, `K` the 40-byte secret and `S` the 20-byte public seed, both
  in hexadecimal.
- Each `OP` is a signature with that key: `sign:M` signs the message `M` (hexadecimal, possibly
  empty) with `Surface.Spec.sign`; `at:R:J:I` signs at position `J` (decimal) with the eighteen FORS
  indices `I` (decimal, separated by commas) and the randomizer `R` (hexadecimal) with `signAt`
  below.
- `--stream` writes each call as it happens. Without it, each operation runs under
  `Hashes.logging` of `Surface/Spec/Trace.lean` and its log is printed after it. A custody key
  makes about 28 million calls to build its top tree, which the log would hold in memory.

Every operation runs the specification's generic function at `Hashes.blake2`. The output is:

- `op keygen`, the calls of `Surface.Spec.keyGen`, then `public-key PK`;
- for each `OP`: `op OP`, its calls, then `signature SIG`, or `signature none` when a counter
  search is exhausted;
- `end`.

A call is one line: the primitive (`blake2s`, `blake2b`, `blake2bKey40` or `blake2bKey20`, the
constructors of `Point`), the key where it has one, and the input bytes, separated by spaces.
Byte strings are lowercase hexadecimal.
-/

open Surface.Spec

namespace TraceDump

/-! ## Output -/

/-- The lowercase hexadecimal digit of `n < 16`, as an ASCII byte. -/
def hexDigit (n : UInt8) : UInt8 := if n < 10 then 48 + n else 87 + n

/-- `out` followed by `data` in lowercase hexadecimal. -/
def pushHex (out : ByteArray) (data : Bytes) : ByteArray :=
  data.foldl (fun (out : ByteArray) (b : UInt8) => (out.push (hexDigit (b >>> 4))).push (hexDigit (b &&& 15))) out

/-- `pre`, then each of `fields` in hexadecimal after a space, then a newline. -/
def line (pre : String) (fields : List Bytes) : ByteArray :=
  let size := pre.utf8ByteSize + fields.foldl (fun n f => n + 1 + 2 * f.size) 1
  let out := (ByteArray.emptyWithCapacity size).append pre.toUTF8
  (fields.foldl (fun out f => pushHex (out.push 32) f) out).push 10

/-- The line of one evaluation of a primitive. -/
def pointLine : Point → ByteArray
  | .blake2s input => line "blake2s" [input]
  | .blake2b input => line "blake2b" [input]
  | .blake2bKey40 key input => line "blake2bKey40" [key.toArray, input]
  | .blake2bKey20 key input => line "blake2bKey20" [key.toArray, input]

/-! ## Running an operation -/

/-- The primitives of `H`, each evaluation passed to `emit` before its result is returned. This is
`Hashes.logging` with the log written out as it grows instead of kept. -/
def emitting (H : Hashes Id) (emit : Point → IO Unit) : Hashes IO where
  blake2s input := do
    emit (.blake2s input)
    return (H.blake2s input).run
  blake2b input := do
    emit (.blake2b input)
    return (H.blake2b input).run
  blake2bKey40 key input := do
    emit (.blake2bKey40 key input)
    return (H.blake2bKey40 key input).run
  blake2bKey20 key input := do
    emit (.blake2bKey20 key input)
    return (H.blake2bKey20 key input).run

/-- An operation of the scheme, generic in the monad as the specification's functions are. -/
abbrev Op (α : Type) := ∀ {m : Type → Type} [Monad m], Hashes m → m α

/-- Runs `op` at `Hashes.blake2` and writes each of its calls to `out`: under `Hashes.logging`,
printing the log after the operation, or, with `stream`, under `emitting`. -/
def run {α : Type} (stream : Bool) (out : IO.FS.Stream) (op : Op α) : IO α := do
  if stream then
    op (emitting Hashes.blake2 fun point => out.write (pointLine point))
  else
    let (result, log) := Id.run ((op Hashes.blake2.logging).run #[])
    for query in log do
      out.write (pointLine query.point)
    return result

/-! ## Signing at a chosen position -/

/-- Signing at position `J` with the FORS indices `indices`, putting `R` in the signature: the
body of `Spec.signDetail` after the randomizer search (steps 2 and 3 of spec section 5), with `J`
and `indices` in place of those of the digest. It lets the dump sign at positions that no message
search reaches, as the Rust test-only `SigningKey::sign_digest` does. -/
def signAt {m : Type → Type} [Monad m] (H : Hashes m) (sk : SecretKey) (R : Node) (J : UInt32)
    (indices : Vector Nat 18) : m (Option Signature) := do
  let k := sk.toSeeds
  let p0 := position 0 J
  let (V0, fors) ← forsSign H k p0 indices
  let some (layer0, V1) ← xmssSign H k p0 V0 | return none
  let p1 := position 1 p0.tree
  let some (layer1, V2) ← xmssSign H k p1 V1 | return none
  let p2 := position 2 p1.tree
  let some (layer2, _) ← xmssSign H k p2 V2 | return none
  return some { R, fors, layer0, layer1, layer2 }

/-! ## Command line -/

/-- The value of a hexadecimal digit. -/
def hexValue (c : Char) : Option UInt8 :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10).toUInt8
  else none

/-- The bytes of a lowercase hexadecimal string. -/
def parseHex (s : String) : Option Bytes :=
  let rec go : List Char → Bytes → Option Bytes
    | [], out => some out
    | hi :: lo :: rest, out => do go rest (out.push ((← hexValue hi) * 16 + (← hexValue lo)))
    | [_], _ => none
  go s.toList #[]

/-- `n` bytes of hexadecimal as a vector. -/
def parseVector (n : Nat) (s : String) : Option (Vector UInt8 n) := do
  let bytes ← parseHex s
  if h : bytes.size = n then some ⟨bytes, h⟩ else none

/-- A signing operation of the command line. -/
inductive Signing where
  | message (M : Bytes)
  | at (R : Node) (J : UInt32) (indices : Vector Nat 18)

/-- Reads `sign:M` or `at:R:J:I`. -/
def parseOp (s : String) : Option Signing :=
  match s.splitOn ":" with
  | ["sign", M] => .message <$> parseHex M
  | ["at", R, J, I] => do
    let R ← parseVector 20 R
    let J ← J.toNat?
    unless J < 2 ^ 32 do none
    let indices ← (I.splitOn ",").mapM (·.toNat?)
    unless indices.all (· < 2 ^ forsHeight) do none
    if h : indices.toArray.size = 18 then
      some (.at R J.toUInt32 ⟨indices.toArray, h⟩)
    else none
  | _ => none

def usage : String :=
  "usage: tracedump [--stream] (regular|custody) K S [sign:M | at:R:J:I0,...,I17]..."

/-- Runs key generation and the operations, writing the dump to `out`. -/
def dump (out : IO.FS.Stream) (stream : Bool) (mode : Mode) (K : Vector UInt8 40) (S : Node)
    (ops : List (String × Signing)) : IO Unit := do
  out.putStrLn "op keygen"
  let sk ← run stream out fun H => Surface.Spec.keyGen H K S mode
  out.write (line "public-key" [sk.publicKey.encode])
  for (text, op) in ops do
    out.putStrLn s!"op {text}"
    let signature ← match op with
      | .message M => run stream out fun H => Surface.Spec.sign H sk M
      | .at R J indices => run stream out fun H => signAt H sk R J indices
    match signature with
    | some sig => out.write (line "signature" [sig.encode])
    | none => out.putStrLn "signature none"
  out.putStrLn "end"
  out.flush

end TraceDump

open TraceDump in
def main (args : List String) : IO UInt32 := do
  let (stream, args) := match args with
    | "--stream" :: rest => (true, rest)
    | rest => (false, rest)
  let parsed : Option (Mode × Vector UInt8 40 × Node × List (String × Signing)) := do
    let mode :: K :: S :: ops := args | none
    let mode ← match mode with
      | "regular" => some Mode.regular
      | "custody" => some Mode.custody
      | _ => none
    let ops ← ops.mapM fun text => (text, ·) <$> parseOp text
    return (mode, ← parseVector 40 K, ← parseVector 20 S, ops)
  let some (mode, K, S, ops) := parsed
    | IO.eprintln usage
      return 2
  dump (← IO.getStdout) stream mode K S ops
  return 0
