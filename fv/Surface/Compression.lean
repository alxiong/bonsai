import Surface.Games

/-!
# Ideal compression functions

The concrete B6 (B6-C): the four hash primitives built from two ideal compression functions, and
the EU-CMA experiment with them.

Plan: `fv/plans/stretch-b6.md`.

**Model.** The compression function `F` of RFC 7693 section 3.2 (`Surface/Blake2.lean`) is a
function of the chaining value `h[0..7]`, the message block `m[0..15]`, the `2w`-bit offset
counter `t` and the final block flag `f`, and of nothing else. Here `F` is replaced by a random
function of `(h, m, t, f)`: one for BLAKE2s (32-bit words) and one for BLAKE2b (64-bit words).
Everything else is `Surface/Blake2.lean`, unchanged:

- the initial chaining value is `Blake2.initState kk nn`, the IV with the parameter block of
  section 2.5 folded into `h[0]`. Keyed and unkeyed calls differ only in it and in the key block;
- the blocks are `Blake2.blocks key msg`: the zero-padded key block, then the zero-padded message;
- the chain of compressions is that of `Blake2.compressBlocks`: every block but the last with the
  byte offset at its end and `f = false`, the last with the message length (plus one block when
  keyed) and `f = true`;
- the digest is the little-endian encoding of the final chaining value, as in `Blake2.hash`.

The counter of a query is the byte offset modulo `2 ^ (2 * w)`, which is all of it that `F`
reads (`v[12]` and `v[13]` in section 3.2).

- `Input W`, `compSpec`: a query is a primitive (BLAKE2s or BLAKE2b) and an input `(h, m, t, f)`;
  the answer is a chaining value of eight words.
- `compressBlocksWith`, `BLAKE2With`, `hashWith`: `compressBlocks`, `BLAKE2` and `hash` of
  `Surface/Blake2.lean` for a compression function `C` in a monad. With `C = pure ∘ F` they are
  the functions of `Surface/Blake2.lean`.
- `compressS`, `compressB`: one compression, as a query to `compSpec`.
- `Spec.Hashes.compression`: the four primitives of the specification with every compression one
  query to `compSpec`, as `Spec.Hashes.blake2` builds them from `Blake2.blake2s` and
  `Blake2.blake2b`.
- `experiment`, `advantage`: the experiment of `Surface/Games.lean`, with the hash oracles
  replaced by the compression oracles: the adversary queries compressions, and key generation,
  the signing oracle and the final verification use `Hashes.compression`. `advantage` answers the
  compression queries with a lazily sampled random oracle.
- `Adversary.QueryBound`: the cost model of `Surface/Games.lean`, with the cost counted in
  compressions.
-/

open OracleSpec OracleComp ENNReal

namespace Surface.Compression

open Spec Blake2

open Blake2.Word (w ofNat toUInt8)

/-! ## The ideal compression functions -/

/-- An input of the compression function `F` of RFC 7693 section 3.2: the chaining value
`h[0..7]`, the message block `m[0..15]`, the `2w`-bit offset counter `t` and the final block flag
`f`. -/
structure Input (W : Type) [Word W] where
  h : Vector W 8
  m : Vector W 16
  t : Fin (2 ^ (2 * w W))
  f : Bool
  deriving DecidableEq

/-- A compression query: BLAKE2s or BLAKE2b, and its input. -/
inductive Query where
  | blake2s (x : Input UInt32)
  | blake2b (x : Input UInt64)
  deriving DecidableEq

/-- The answer to a compression query: a chaining value of eight words. -/
def Query.Out : Query → Type
  | .blake2s _ => Vector UInt32 8
  | .blake2b _ => Vector UInt64 8

/-- The compression oracles: one oracle with a query for each `Query`. Queries of different
primitives or with different inputs are different queries. -/
abbrev compSpec : OracleSpec Query := Query.Out

/-- Uniform sampling of an answer: eight uniform words. -/
instance : (x : Query) → SampleableType x.Out
  | .blake2s _ => inferInstanceAs (SampleableType (Vector UInt32 8))
  | .blake2b _ => inferInstanceAs (SampleableType (Vector UInt64 8))

/-! ## BLAKE2 from a compression function (RFC 7693 section 3.3) -/

variable {m : Type → Type} [Monad m] {W : Type} [Word W]

/-- The `2w`-bit offset counter of the byte offset `t`. -/
def counter (t : Nat) : Fin (2 ^ (2 * w W)) := Fin.ofNat _ t

/-- `Blake2.compressBlocks` with the compression function `C`: the compression loop of section 3.3
from chaining value `h`, for blocks `d` that start at byte offset `t`. Every block but the last is
compressed with the byte offset at its end and `f = false`; the last block with counter `tLast`
and `f = true`. -/
def compressBlocksWith (C : Input W → m (Vector W 8)) (h : Vector W 8) (t tLast : Nat) :
    List (Vector W 16) → m (Vector W 8)
  | [] => pure h
  | [di] => C ⟨h, di, counter tLast, true⟩
  | di :: d => do
    let h ← C ⟨h, di, counter (t + bb W), false⟩
    compressBlocksWith C h (t + bb W) tLast d

/-- `Blake2.BLAKE2` with the compression function `C`: the final chaining value for the padded
blocks `d`, message length `ll`, key length `kk` and digest length `nn`, from `initState kk nn`. -/
def BLAKE2With (C : Input W → m (Vector W 8)) (d : List (Vector W 16)) (ll kk nn : Nat) :
    m (Vector W 8) :=
  compressBlocksWith C (initState kk nn) 0 (if kk = 0 then ll else ll + bb W) d

/-- The `nn` digest bytes of a final chaining value: bytes `0..nn-1` of its little-endian
encoding, as in `Blake2.hash`. -/
def digest (nn : Nat) (h : Vector W 8) : Vector UInt8 nn :=
  (Vector.range nn).map fun j =>
    toUInt8 (h.toArray.getD (j / wb W) (ofNat 0) >>> ofNat (8 * (j % wb W)))

/-- `Blake2.hash` with the compression function `C`: the `nn`-byte digest of `msg` under `key`
(empty for unkeyed hashing). -/
def hashWith (C : Input W → m (Vector W 8)) (nn : Nat) (key msg : Array UInt8) :
    m (Vector UInt8 nn) := do
  let h ← BLAKE2With C (blocks key msg) msg.size key.size nn
  pure (digest nn h)

/-! ## The primitives of the specification -/

/-- One BLAKE2s compression: a query to `compSpec`. -/
def compressS {m : Type → Type} [HasQuery compSpec m] (x : Input UInt32) : m (Vector UInt32 8) :=
  HasQuery.query (spec := compSpec) (.blake2s x)

/-- One BLAKE2b compression: a query to `compSpec`. -/
def compressB {m : Type → Type} [HasQuery compSpec m] (x : Input UInt64) : m (Vector UInt64 8) :=
  HasQuery.query (spec := compSpec) (.blake2b x)

/-- The four primitives as RFC 7693 BLAKE2 with default parameters (spec section 3), with every
compression one query to `compSpec`: a 32-byte BLAKE2s digest cut to its first 20 bytes, and a
64-byte BLAKE2b digest, unkeyed or keyed. This is `Spec.Hashes.blake2` with the compression
function `F` replaced by the oracles. -/
def _root_.Surface.Spec.Hashes.compression {m : Type → Type} [Monad m] [HasQuery compSpec m] :
    Hashes m where
  blake2s input := do
    let digest ← hashWith compressS 32 #[] input
    pure (Vector.ofFn fun i : Fin 20 => digest[i])
  blake2b input := hashWith compressB 64 #[] input
  blake2bKey40 key input := hashWith compressB 64 key.toArray input
  blake2bKey20 key input := hashWith compressB 64 key.toArray input

/-! ## The experiment -/

/-- The oracles of the experiment: uniform sampling (`unifSpec`) and the compression oracles. -/
abbrev gameSpec := unifSpec + compSpec

/-- An adversary: from the public-key bytes it outputs a message and signature bytes, using
uniform sampling, the compression oracles and the signing oracle. -/
structure Adversary where
  main (pk : Bytes) : OracleComp (gameSpec + Games.signSpec) (Bytes × Bytes)

/-- The signing oracle of the key `sk`: the specification's `sign` with the hashes built from the
compression oracles, with the signature encoded. `none` is an exhausted counter search. -/
def signingOracle (sk : SecretKey) : QueryImpl Games.signSpec (OracleComp gameSpec) :=
  ⟨fun M => do return (← sign Hashes.compression sk M).map Signature.encode⟩

/-- The EU-CMA experiment of `Games.experiment` for a key of mode `mode`, with the hashes built
from the compression oracles. It returns whether the adversary wins. -/
def experiment (mode : Mode) (A : Adversary) : OracleComp gameSpec Bool := do
  let K ← $ᵗ Vector UInt8 40
  let S ← $ᵗ Node
  let sk ← keyGen Hashes.compression K S mode
  let pk := sk.publicKey.encode
  let ((M, sig), signed) ← runWithLoggedOracle (signingOracle sk) (A.main pk)
  let valid ← verify Hashes.compression pk M sig
  return valid && !signed.wasQueried M

/-- The EU-CMA advantage: the probability that the adversary wins when the compression oracles are
lazily sampled random oracles, starting from the empty table. -/
noncomputable def advantage (mode : Mode) (A : Adversary) : ℝ≥0∞ :=
  Pr{let win ← (simulateQ compSpec.romImpl (experiment mode A)).run' ∅}[win = true]

/-! ## Query counting -/

/-- Whether a query of the adversary goes to the compression oracles. -/
def isCompQuery : (gameSpec + Games.signSpec).Domain → Bool
  | .inl (.inr _) => true
  | _ => false

/-- Whether a query of the adversary goes to the signing oracle. -/
def isSignQuery : (gameSpec + Games.signSpec).Domain → Bool
  | .inr _ => true
  | _ => false

/-- The adversary's program followed by the verification of its output under `pk`. Its
compression queries are the adversary's cost. -/
def Adversary.forgeAndVerify (A : Adversary) (pk : Bytes) :
    OracleComp (gameSpec + Games.signSpec) Bool := do
  let (M, sig) ← A.main pk
  verify Hashes.compression pk M sig

/-- The adversary has cost at most `q` and makes at most `qs` signing queries, for every public
key and on every execution path. The cost is the number of compression queries, repeated ones
included, of the adversary followed by the verification of its output. -/
structure Adversary.QueryBound (A : Adversary) (q qs : ℕ) : Prop where
  /-- At most `q` compression queries, including those that verify the output. -/
  comp : ∀ pk, IsQueryBoundP (A.forgeAndVerify pk) (isCompQuery · = true) q
  /-- At most `qs` signing queries. -/
  sign : ∀ pk, IsQueryBoundP (A.main pk) (isSignQuery · = true) qs

end Surface.Compression
