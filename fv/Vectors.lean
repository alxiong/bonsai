import Surface.Spec.Concrete

/-!
# Test vectors

Executable that writes `vectors/kat.json` from the specification.

Plan: `fv/plans/rust-refinement.md` (test vectors).

- `vectors` writes the file to standard output, and `vectors --out FILE` writes it to `FILE`.
- `vectors --check FILE` generates the file and compares it byte for byte with `FILE`. On a
  difference it prints the case and the field of the first line that differs, and exits with 1.

Keys, signatures and the values that honest cases record come from `Surface.Spec.Concrete`. This
file fixes the inputs of each case, derives each rejection case from an honest signature, and
prints the cases in the layout of the Rust generator (`src/tests.rs`), in its order. Every case
is checked before printing: `Concrete.verify` returns the recorded `valid`.
-/

open Surface.Spec

namespace Vectors

/-! ## Key inputs and messages -/

/-- The 40-byte secret K and the 20-byte public seed S of a test key. -/
structure KeyInputs where
  secret : MasterKey
  pkSeed : Node

/-- Inputs of the Ledger fixture keys. Byte `i` of a 20-byte block with role byte `role` is
`role ^ counter[i % 4] ^ (29 · i mod 256)`, where `counter` is `number` as four little-endian
bytes. The two blocks of K have role bytes `roles[0]` and `roles[1]`, and S has `roles[2]`. -/
def ledgerInputs (number : UInt32) (roles : Array UInt8) : KeyInputs :=
  let counter : Array UInt8 :=
    #[number.toUInt8, (number >>> 8).toUInt8, (number >>> 16).toUInt8, (number >>> 24).toUInt8]
  let byte (role : UInt8) (i : Nat) : UInt8 := role ^^^ counter.getD (i % 4) 0 ^^^ i.toUInt8 * 29
  { secret := ⟨Vector.ofFn fun i => byte (roles.getD (i.val / 20) 0) (i.val % 20)⟩
    pkSeed := Vector.ofFn fun i => byte (roles.getD 2 0) i.val }

/-- Inputs of fixture key `keyNumber`: the Ledger inputs with role bytes `0xc5`, `0xc6`, `0xc7`. -/
def fixtureInputs (keyNumber : UInt32) : KeyInputs :=
  ledgerInputs keyNumber #[5 ^^^ 0xc0, 6 ^^^ 0xc0, 7 ^^^ 0xc0]

/-- Fixture message `number`: an ASCII prefix, then `be32(number)`. -/
def fixtureMessage (number : UInt32) : Bytes :=
  ascii "ZPQ-B2SB-160 fixture message no." ++ be32 number

/-- K is the bytes 0 to 39 and S the bytes 40 to 59. -/
def countingInputs : KeyInputs :=
  { secret := ⟨Vector.ofFn fun i => i.val.toUInt8⟩
    pkSeed := Vector.ofFn fun i => (40 + i.val).toUInt8 }

/-- K and S are all zero. -/
def zeroInputs : KeyInputs :=
  { secret := ⟨Vector.replicate 40 0⟩, pkSeed := Vector.replicate 20 0 }

/-- Key generation from `inputs`. The attributes keep the compiler from evaluating a call with
constant arguments as a closed term at start-up, so that each call runs in its task. -/
@[noinline, never_extract]
def keyGen (inputs : KeyInputs) (mode : Mode) : SecretKey :=
  Concrete.keyGen inputs.secret inputs.pkSeed mode

/-! ## Cases -/

/-- What a case records about an honest signature: the key inputs, the key and the intermediate
values of signing. -/
structure Honest where
  inputs : KeyInputs
  sk : SecretKey
  detail : SignDetail

/-- One case of the file. `honest` is present when the signature is the signer's output for the
key inputs it records. -/
structure Case where
  name : String
  comment : String
  valid : Bool
  publicKey : Bytes
  message : Bytes
  signature : Bytes
  honest : Option Honest := none

/-- The case of the honest signature of `message` under `sk`. -/
def honestCase (name comment : String) (inputs : KeyInputs) (sk : SecretKey) (message : Bytes) :
    Except String Case := do
  let some detail := Concrete.signDetail sk message
    | throw s!"{name}: signing ended without a signature"
  return { name, comment, valid := true, publicKey := sk.publicKey.encode, message,
           signature := detail.signature.encode, honest := some { inputs, sk, detail } }

/-- A rejected case. -/
def invalid (name comment : String) (publicKey message signature : Bytes) : Case :=
  { name, comment, valid := false, publicKey, message, signature }

/-- `bytes` with the least significant bit of byte `i` flipped. -/
def flip (bytes : Bytes) (i : Nat) : Bytes := bytes.modify i (· ^^^ 1)

/-! ## Re-signing one layer

A one-time signature does not change the root of its tree, so a signature that takes another
counter in one layer is the honest signature with the counter and the chain values of that layer
replaced. -/

/-- The positions of the one-time keys on the path of position `J`, from layer 0. -/
def positions (J : HypertreeIndex) : Vector Position 3 :=
  let p0 := position 0 J
  let p1 := position 1 p0.tree
  #v[p0, p1, position 2 p1.tree]

/-- The node that the one-time key of layer `layer` signs: the FORS public key at layer 0, and
the root of the tree of the layer below at layers 1 and 2. -/
def signedAt (detail : SignDetail) : Fin 3 → Node
  | 0 => detail.forsPublicKey
  | 1 => detail.layerRoots[0]
  | 2 => detail.layerRoots[1]

/-- The first counter from `start` upward whose digit hash for the node `V` under the key at `p`
satisfies `accept`, with the digits of that hash. -/
def counterFrom (S : Node) (p : Position) (V : Node) (accept : Node → Bool) (start : UInt32) :
    Option (UInt32 × Vector Nat 53) :=
  Id.run <| searchFrom (m := Id)
    (fun c => do
      let G ← digitHash Hashes.blake2 S p V c
      return if accept G then some (digits G) else none)
    (2 ^ 32 - start.toNat) start

/-- `sig` with the counter and the chain values of layer `layer` replaced. -/
def withOts (sig : Signature) (counter : UInt32) (chains : Vector Node 53) :
    Fin 3 → Signature
  | 0 => { sig with layer0 := { sig.layer0 with counter, chains } }
  | 1 => { sig with layer1 := { sig.layer1 with counter, chains } }
  | 2 => { sig with layer2 := { sig.layer2 with counter, chains } }

/-- The signature of `detail` with layer `layer` signed by the first counter from `start` whose
digit hash satisfies `accept`: that counter, and each chain secret advanced by its digit. -/
def resign (sk : SecretKey) (detail : SignDetail) (layer : Fin 3) (accept : Node → Bool)
    (start : UInt32) : Option Bytes := do
  let p := (positions detail.J)[layer]
  let (counter, ds) ← counterFrom sk.S p (signedAt detail layer) accept start
  let chains := Id.run <| Vector.ofFnM fun i : Fin 53 =>
    otsChainValue Hashes.blake2 sk.toSeeds p i ds[i]
  return (withOts detail.signature counter chains layer).encode

/-- A digit hash with a zero leading bit whose digits do not sum to 232. -/
def wrongSum (G : Node) : Bool := isLeadingBitZero G && (digits G).sum != digitSum

/-- A digit hash with the leading bit set whose digits sum to 232. -/
def highBit (G : Node) : Bool := !isLeadingBitZero G && (digits G).sum == digitSum

/-! ## The case list -/

/-- The comment of the three digit-sum cases. -/
def digitSumComment : String :=
  "Signed with a counter whose digits do not add up to 232 in one hypertree layer (0 is the " ++
  "bottom layer). Every hash in the signature is consistent and it recovers the right root, so " ++
  "only the digit-sum rule rejects it."

/-- The comment of the three leading-bit cases. -/
def highBitComment : String :=
  "All digits sum to 232, but the leading digest bit is set in this layer."

/-- The comment of `second-counter-in-layer-0`. -/
def secondCounterComment : String :=
  "Valid, and verifiers must accept it. Same key and message as 32-byte-message, but the " ++
  "bottom layer uses the second qualifying counter instead of the smallest. Signers must never " ++
  "produce this: together with 32-byte-message it deliberately releases a second digit set from " ++
  "one one-time key of a public test key."

/-- The case of layer `layer` re-signed with the first counter that `accept` takes. -/
def resignedCase (name comment : String) (base : Case) (layer : Fin 3) (accept : Node → Bool) :
    Except String Case := do
  let some h := base.honest | throw s!"{name}: the base case is not honest"
  let some signature := resign h.sk h.detail layer accept 0
    | throw s!"{name}: the counter search is exhausted"
  return invalid name comment base.publicKey base.message signature

/-- The cases that change one bit, the length, the message or the key of the honest signature
`base` (32-byte-message). `other` is the public key of the all-zero inputs. -/
def mutatedCases (base : Case) (other : Bytes) : Array Case :=
  let pk := base.publicKey
  let M := base.message
  let sig := base.signature
  let flips : Array (String × String × Nat) := #[
    ("randomizer-changed", "One bit of the randomizer changed.", offsetR),
    ("fors-secret-changed", "One bit of the first FORS secret changed.", offsetFors),
    ("fors-path-changed", "One bit of the first FORS sibling changed.", offsetFors + nodeBytes),
    ("one-time-counter-changed", "One bit of the bottom layer's counter changed.",
      offsetOts 0 + counterBytes - 1),
    ("one-time-signature-changed", "One bit of the first chain value of the bottom layer changed.",
      offsetOts 0 + counterBytes),
    ("hypertree-path-changed", "One bit of the first hypertree sibling changed.", offsetPath 0),
    ("pruned-sibling-changed",
      "One bit of the last byte, in the last omitted sibling of the top authentication " ++
        "path, changed.",
      signatureBytes - 1)]
  flips.map (fun (name, comment, i) => invalid name comment pk M (flip sig i)) ++ #[
    invalid "message-changed"
      "A valid signature checked against a message that differs in one bit." pk (flip M 31) sig,
    invalid "signature-one-byte-short" "A valid signature without its last byte." pk M
      (sig.extract 0 (signatureBytes - 1)),
    invalid "signature-one-byte-long" "A valid signature followed by one extra byte." pk M
      (sig.push 0),
    invalid "public-seed-changed" "One bit of the public seed changed." (flip pk 0) M sig,
    invalid "public-root-changed" "One bit of the public root changed."
      (flip pk (publicKeyBytes - 1)) M sig,
    invalid "public-key-one-byte-short"
      "A valid signature checked against a public key without its last byte."
      (pk.extract 0 (publicKeyBytes - 1)) M sig,
    invalid "another-key"
      "A valid signature checked against the public key of the all-zero seeds." other M sig]

/-- The valid case whose bottom layer takes the second qualifying counter: the first counter
after the honest one that qualifies. -/
def secondCounterCase (base : Case) : Except String Case := do
  let some h := base.honest | throw "second-counter-in-layer-0: the base case is not honest"
  let some signature :=
      resign h.sk h.detail 0 qualifies (h.detail.signature.layer0.counter + 1)
    | throw "second-counter-in-layer-0: the counter search is exhausted"
  return { name := "second-counter-in-layer-0", comment := secondCounterComment, valid := true,
           publicKey := base.publicKey, message := base.message, signature }

/-- The custody case: the first fixture message, numbered from 0, whose position J has bit 31
set. The search computes only the randomizer and its digest, and the chosen message is signed
once. -/
def custodyCase (sk : SecretKey) : Except String Case := do
  let found := Id.run <| searchFrom (m := Id)
    (fun i => do
      let candidate ← findRandomizer Hashes.blake2 sk (fixtureMessage i)
      return match candidate with
        | some (_, _, D) => if positionJ D &&& 0x80000000 != 0 then some () else none
        | none => none)
    (2 ^ 32) 0
  let some (i, ()) := found | throw "custody-high-position: no message has bit 31 set"
  honestCase "custody-high-position" "Full top tree, position bit 31 set." countingInputs sk
    (fixtureMessage i)

/-- Fails unless `Concrete.verify` returns the recorded `valid` for each case. -/
def selfCheck (cases : Array Case) : Except String (Array Case) := do
  for c in cases do
    unless Concrete.verify c.publicKey c.message c.signature == c.valid do
      throw s!"{c.name}: verify does not return the recorded valid ({c.valid})"
  return cases

/-- Computes the cases in tasks and returns them in file order. Each key is generated once; the
custody key, whose top tree has 65,536 leaves, in a dedicated thread. -/
def cases : IO (Array Case) := do
  let custodyKey := Task.spawn (prio := .dedicated) fun _ => keyGen countingInputs .custody
  let countingKey := Task.spawn fun _ => keyGen countingInputs .regular
  let fixtureKey := Task.spawn fun _ => keyGen (fixtureInputs 0) .regular
  let zeroKey := Task.spawn fun _ => keyGen zeroInputs .regular
  let message32 : Bytes := (Array.range 32).map (·.toUInt8)
  let longMessage : Bytes := (Array.range 300).map fun i => (i * 7 % 256).toUInt8
  let one (job : Except String Case) : Except String (Array Case) := job.map (#[·])
  let base := countingKey.map fun sk =>
    honestCase "32-byte-message" "A message the size of a transaction digest." countingInputs sk
      message32
  let resigned (name comment : String) (layer : Fin 3) (accept : Node → Bool) :=
    base.map fun b => one (b >>= fun b => resignedCase name comment b layer accept)
  let jobs : Array (Task (Except String (Array Case))) := #[
    fixtureKey.map fun sk => one <| honestCase "fixture-key-message-130"
      "The first message of the Ledger research firmware, also stored as 130.sig."
      (fixtureInputs 0) sk (fixtureMessage 130),
    countingKey.map fun sk => one <| honestCase "empty-message" "A message of no bytes."
      countingInputs sk #[],
    base.map one,
    zeroKey.map fun sk => one <| honestCase "long-message"
      "A 300-byte message under all-zero seeds." zeroInputs sk longMessage,
    countingKey.map fun sk => one do
      let some other := Concrete.sign sk (ascii "another message")
        | throw "signature-for-another-message: signing ended without a signature"
      return invalid "signature-for-another-message"
        "A valid signature of a different message under the same key."
        sk.publicKey.encode message32 other.encode,
    resigned "digit-sum-wrong-in-layer-0" digitSumComment 0 wrongSum,
    resigned "digit-sum-wrong-in-layer-1" digitSumComment 1 wrongSum,
    resigned "digit-sum-wrong-in-layer-2" digitSumComment 2 wrongSum,
    resigned "high-bit-bottom" highBitComment 0 highBit,
    resigned "high-bit-middle" highBitComment 1 highBit,
    resigned "high-bit-top" highBitComment 2 highBit,
    base.bind fun b => zeroKey.map fun zero =>
      b.map fun b => mutatedCases b zero.publicKey.encode,
    base.map fun b => one (b >>= secondCounterCase),
    custodyKey.map fun sk => one (custodyCase sk)]
  let checked := jobs.map (·.map (· >>= selfCheck))
  let mut all := #[]
  for job in checked do
    match ← IO.wait job with
    | .ok cs => all := all ++ cs
    | .error message => throw (IO.userError message)
  return all

/-! ## JSON

The layout of the Rust generator: two-space indentation, one field per line, lowercase
hexadecimal, `", "` between array items and a final newline. No string needs an escape. -/

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList.getD n '?'

def hex (bytes : Bytes) : String :=
  String.ofList (bytes.toList.flatMap fun b => [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)])

def quoted (s : String) : String := "\"" ++ s ++ "\""

def natList (xs : List Nat) : String := "[" ++ ", ".intercalate (xs.map toString) ++ "]"

def stringList (xs : List String) : String := "[" ++ ", ".intercalate (xs.map quoted) ++ "]"

def nodeList (xs : List Node) : String := stringList (xs.map (hex ·.toArray))

/-- The fields of a case in order, with their JSON values. -/
def Case.fields (c : Case) : Array (String × String) :=
  let common := #[("name", quoted c.name), ("comment", quoted c.comment),
    ("valid", toString c.valid), ("public_key", quoted (hex c.publicKey)),
    ("message", quoted (hex c.message)), ("signature", quoted (hex c.signature))]
  match c.honest with
  | none => common
  | some h =>
    let sig := h.detail.signature
    let modeFields := match h.sk.mode with
      | .regular => #[("mode", quoted "regular"),
          ("omitted_siblings", nodeList sig.omittedSiblings.toList)]
      | .custody => #[("mode", quoted "custody")]
    common ++ modeFields ++ #[
      ("secret", quoted (hex h.inputs.secret.bytes.toArray)),
      ("pk_seed", quoted (hex h.inputs.pkSeed.toArray)),
      ("derived_sk_seed", quoted (hex h.sk.skSeed.toArray)),
      ("derived_sk_prf", quoted (hex h.sk.skPrf.toArray)),
      ("randomizer_counter", toString h.detail.randomizerCounter.toNat),
      ("fors_leaves", natList h.detail.forsIndices.toList),
      ("hypertree_index", toString h.detail.J.toNat),
      ("fors_public_key", quoted (hex h.detail.forsPublicKey.toArray)),
      ("one_time_counters", natList (sig.counters.toList.map (·.toNat))),
      ("layer_roots", nodeList h.detail.layerRoots.toList)]

/-- A line of the file and the place it belongs to: the header, or a case and a field. -/
structure Line where
  place : String
  text : String

/-- `items` as lines, each followed by a comma except the last. -/
def separated (items : Array Line) : Array Line :=
  items.mapIdx fun i line =>
    if i + 1 < items.size then { line with text := line.text ++ "," } else line

/-- The lines of the file. -/
def lines (cases : Array Case) : Array Line :=
  let header (field value : String) : Line :=
    { place := s!"header, field {field}", text := s!"  \"{field}\": {value}," }
  let label := (String.fromUTF8? ⟨keyLabel⟩).getD ""
  let hashP : Vector UInt8 64 := Hashes.blake2.paramHash
  let start : Array Line := #[
    { place := "header", text := "{" },
    header "scheme" (quoted "ZPQ-B2SB-160"),
    header "public_key_bytes" (toString publicKeyBytes),
    header "signature_bytes" (toString signatureBytes),
    header "key_label" (quoted label),
    header "parameter_block" (quoted (hex parameterBlock)),
    header "parameter_block_blake2b" (quoted (hex hashP.toArray)),
    { place := "header", text := "  \"cases\": [" }]
  let body := cases.mapIdx fun i c =>
    let place := s!"case {c.name}"
    let fields := separated (c.fields.map fun (field, value) =>
      { place := s!"{place}, field {field}", text := s!"      \"{field}\": {value}" })
    let close := if i + 1 < cases.size then "    }," else "    }"
    #[{ place, text := "    {" : Line }] ++ fields ++ #[{ place, text := close }]
  start ++ body.flatten ++ #[{ place := "end", text := "  ]" }, { place := "end", text := "}" }]

/-- The file: the lines, each ended by a newline. -/
def render (ls : Array Line) : String := String.join (ls.toList.map (·.text ++ "\n"))

/-! ## Command line -/

/-- Compares the generated lines with the file at `path`. Prints the first difference, or that
the file matches. -/
def check (path : System.FilePath) (ls : Array Line) (count : Nat) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile path
  if bytes == (render ls).toUTF8 then
    IO.println s!"{path}: identical to the generated file ({count} cases)"
    return 0
  let some text := String.fromUTF8? bytes
    | IO.eprintln s!"{path}: not UTF-8"
      return 1
  let fileLines := (text.splitOn "\n").toArray
  let generated := ls.map (·.text) |>.push ""
  let firstDiff := (List.range (max fileLines.size generated.size)).find? fun i =>
    fileLines[i]? != generated[i]?
  match firstDiff with
  | some i =>
    let place := (ls[i]?.map (·.place)).getD "after the end of the generated file"
    IO.eprintln s!"{path}: line {i + 1} differs ({place})"
    IO.eprintln s!"  file:      {(fileLines[i]?.getD "<none>").take 160}"
    IO.eprintln s!"  generated: {(generated[i]?.getD "<none>").take 160}"
  | none => IO.eprintln s!"{path}: differs from the generated file"
  return 1

end Vectors

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    IO.print (Vectors.render (Vectors.lines (← Vectors.cases)))
    return 0
  | ["--out", path] =>
    IO.FS.writeFile path (Vectors.render (Vectors.lines (← Vectors.cases)))
    return 0
  | ["--check", path] =>
    let start ← IO.monoMsNow
    let cases ← Vectors.cases
    IO.println s!"generated {cases.size} cases in {(← IO.monoMsNow) - start} ms"
    Vectors.check path (Vectors.lines cases) cases.size
  | _ =>
    IO.eprintln "usage: vectors [--out FILE | --check FILE]"
    return 2
