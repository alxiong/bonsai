import Surface.Spec.Address
import Surface.Blake2

/-!
# Hash roles

The structure `Hashes m`, the ten calls of the specification on top of it (F, H, T, G, the two
digest stages, the parameter hash and the keyed derivations), and the secret K as `MasterKey`.

Plan: `fv/plans/layout.md`, `fv/plans/assumptions.md` (the random-oracle declaration); spec
sections 3 and 4.

Every hash of the specification goes through this file. Spec section 3 uses four primitives
(unkeyed BLAKE2s-256 truncated to 20 bytes, unkeyed BLAKE2b-512, and BLAKE2b-512 keyed by 40 or
by 20 bytes) and ten calls of them, each with its own input layout. The file keeps the two apart:
the calls build exact input bytes, and the primitives are an argument.

- `Point` is one evaluation of a primitive: the primitive, its key where it has one, and the exact
  input bytes. `Point.Out` is the type of its result: 20 bytes (`Node`) for BLAKE2s and 64 bytes
  (`Digest512`) for BLAKE2b.
- `Hashes m` holds the four hash primitives in one field,
  `query : (point : Point) → m point.Out`. A primitive takes exactly the byte string that the
  specification hashes.
- `Call` and `Call.point` are the table "Separate inputs for separate roles" of spec section 3:
  the ten calls with their arguments, and the point each one evaluates.
- `Hashes.F` to `Hashes.sibling` are the ten calls as functions. Every hash of the specification
  is one of them. T, the seed derivation, the randomizer and the derived sibling keep the first
  20 bytes of the BLAKE2b digest (`first20`); I, D and the parameter hash keep all 64.
- `MasterKey` is the 40-byte secret K of key generation. `MasterKey.skSeed` and
  `MasterKey.skPrf` are the seed derivation `Hashes.seed` with role byte 0 and with role byte 1.
- `PublicKey` (the public seed `S` and `PK.root`) and its 40-byte encoding `PublicKey.encode` are
  here because the first digest stage I hashes the encoded public key. Its decoder
  `PublicKey.decode` is in `Signature.lean`, with the rest of the codec of spec section 7. The
  signer's state, `Seeds` and `SecretKey`, is in `Keys.lean`.
- `Hashes.blake2` is the instance with BLAKE2 (RFC 7693, `Surface/Blake2.lean`), in the monad
  `Id`.

Within one key, distinct calls evaluate distinct points (ENC2: `point_injOn_ofSeed` in
`Bonsai/Enc.lean`): the roles differ in their primitive, their key, their length or their
leading bytes, and within F, H and T the address differs (`Address.lean`). This is what lets the
security proofs treat the roles as separate functions although they share four primitives.

## Why the hashes are generic in a monad

Every function of the specification takes `H : Hashes m` and returns its result in `m`. The
specification is written once, and the monad says what a hash call is.

- `m = Id`: a call returns its value. `Hashes.blake2` is BLAKE2, and `Surface/Spec/Concrete.lean`
  runs the specification with it for the test vectors and for the refinement of the Rust code. A
  fixed hash family `H : Hashes Id` of the standard-model statements and the table
  `Hashes.ofTable` of `ROM/Bridge.lean` are also in `Id`.
- `m = OracleComp spec`: a call is a query to an oracle. With `Hashes.oracle`
  (`Surface/Oracle.lean`) each call is one query to the random oracle, and this is how the
  security games of `Surface/Games.lean` run the specification. With `Hashes.compression`
  (`Surface/Compression.lean`) each call is BLAKE2 over queries to two ideal compression
  functions.
- `m = Option`: a call is a lookup. `Hashes.ofCache` (`ROM/Bridge.lean`) reads a cache of the
  random oracle: a call returns `some` of the cached answer at a point that the cache holds and
  `none` at every other point, so a computation returns `none` if it evaluates a point outside
  the cache.
- `m = StateT (Array Query) m'`: a call also records itself. `Hashes.logging`
  (`Surface/Spec/Trace.lean`) appends each evaluation to a log, for `verifyTrace` and for the
  executable `tracedump`. With `--stream`, `tracedump` uses an instance in `IO` that prints each
  call instead.

The proofs define further instances, in state and writer monads, next to the lemmas that use
them.

So the function that the test vectors run, the function that the Rust code is proven to compute,
and the function that the security games attack are one definition, at different instances.
-/

namespace Surface.Spec

variable {m : Type → Type}

/-! ## The four primitives -/

/-- One evaluation of a primitive: the primitive, the key where it has one, and the exact input
bytes. -/
inductive Point where
  /-- Unkeyed BLAKE2s-256, truncated to the first 20 bytes of the digest. -/
  | blake2s (input : Bytes)
  /-- Unkeyed BLAKE2b-512. -/
  | blake2b (input : Bytes)
  /-- BLAKE2b-512 with a 40-byte key. -/
  | blake2bKey40 (key : Vector UInt8 40) (input : Bytes)
  /-- BLAKE2b-512 with a 20-byte key. -/
  | blake2bKey20 (key : Vector UInt8 20) (input : Bytes)
  deriving DecidableEq

/-- The type of the result at a point: 20 bytes for BLAKE2s and 64 bytes for BLAKE2b. -/
abbrev Point.Out : Point → Type
  | .blake2s _ => Node
  | .blake2b _ => Digest512
  | .blake2bKey40 _ _ => Digest512
  | .blake2bKey20 _ _ => Digest512

/-- The four hash primitives of the specification, with results in the monad `m`. There is one
field: `query point` evaluates the primitive of `point` on its key and its input bytes. -/
structure Hashes (m : Type → Type) where
  query : (point : Point) → m point.Out

/-! ## The table of calls (spec section 3, "Separate inputs for separate roles") -/

/-- A public key: the public seed `S` and the root `PK.root` of the top tree. -/
structure PublicKey where
  S : Node
  root : Node
  deriving DecidableEq

/-- The 40 bytes `S || PK.root`. -/
def PublicKey.encode (pk : PublicKey) : Bytes := pk.S.toArray ++ pk.root.toArray

/-- The 40-byte secret K that key generation takes (spec section 4). SK.seed and SK.prf are
derived from it, with `MasterKey.skSeed` and `MasterKey.skPrf`, and nothing else uses it. It is a
type of its own so that no other 40 bytes pass for the secret. -/
structure MasterKey where
  bytes : Vector UInt8 40
  deriving DecidableEq

/-- The ten calls of the table, each with its arguments. `S` is the public seed. -/
inductive Call where
  /-- F: chain step, FORS leaf, one-time and FORS secret. -/
  | F (S : Node) (A : Address) (X : Node)
  /-- Digit hash G of the node `V` and the counter `c`. -/
  | G (S : Node) (A : Address) (V : Node) (c : UInt32)
  /-- H: FORS and XMSS parents, from the left child `L` and the right child `R`. -/
  | H (S : Node) (A : Address) (L R : Node)
  /-- T: FORS roots or chain ends `X` to a public key. -/
  | T (S : Node) (A : Address) (X : Array Node)
  /-- First digest stage I of the message `M`. -/
  | I (R : Node) (pk : PublicKey) (M : Bytes)
  /-- Digest D, from the first stage `digestI`. -/
  | D (R : Node) (S : Node) (digestI : Digest512)
  /-- Parameter hash. -/
  | paramHash
  /-- Secret seeds, from the secret `K` and the parameter hash `hashP`. The role byte `role` is
  0 for SK.seed and 1 for SK.prf. -/
  | seed (K : MasterKey) (mode : Mode) (role : UInt8) (hashP : Digest512)
  /-- Randomizer R, from SK.prf, the message `M` and the counter `c`. -/
  | randomizer (prf : Node) (S : Node) (M : Bytes) (c : UInt32)
  /-- Derived sibling, from SK.prf. -/
  | sibling (prf : Node) (S : Node) (A : Address)
  deriving DecidableEq

/-- The point that each call evaluates: the columns "Hash" and "Input, in order" of the table. -/
def Call.point : Call → Point
  | .F S A X => .blake2s (S.toArray ++ zeros 44 ++ A.encode ++ X.toArray)
  | .G S A V c => .blake2s (digitLabel ++ S.toArray ++ A.encode ++ V.toArray ++ be32 c)
  | .H S A L R => .blake2s (S.toArray ++ zeros 44 ++ A.encode ++ L.toArray ++ R.toArray)
  | .T S A X => .blake2b (S.toArray ++ zeros 108 ++ A.encode ++ concatNodes X)
  | .I R pk M => .blake2b (messageLabel ++ R.toArray ++ pk.encode ++ M)
  | .D R S digestI => .blake2b (digestLabel ++ R.toArray ++ S.toArray ++ digestI.toArray ++ zeros 4)
  | .paramHash => .blake2b parameterBlock
  | .seed K mode role hashP =>
    .blake2bKey40 K.bytes (keyLabel ++ #[mode.byte, role] ++ hashP.toArray)
  | .randomizer prf S M c => .blake2bKey20 prf (S.toArray ++ messageLabel ++ M ++ be32 c)
  | .sibling prf S A => .blake2bKey20 prf (S.toArray ++ siblingLabel ++ A.encode)

/-! ## The calls as functions -/

variable [Monad m]

/-- **F**(A, X) = first20(BLAKE2s-256(S || 44 zero bytes || A || X)). -/
def Hashes.F (H : Hashes m) (S : Node) (A : Address) (X : Node) : m Node :=
  H.query (Call.F S A X).point

/-- The digit hash G = first20(BLAKE2s-256(digit label || S || A || V || c)). -/
def Hashes.G (H : Hashes m) (S : Node) (A : Address) (V : Node) (c : UInt32) : m Node :=
  H.query (Call.G S A V c).point

/-- **H**(A, L, R) = first20(BLAKE2s-256(S || 44 zero bytes || A || L || R)). -/
def Hashes.H (H : Hashes m) (S : Node) (A : Address) (L R : Node) : m Node :=
  H.query (Call.H S A L R).point

/-- **T**(A, X) = first20(BLAKE2b-512(S || 108 zero bytes || A || X)). -/
def Hashes.T (H : Hashes m) (S : Node) (A : Address) (X : Array Node) : m Node :=
  first20 <$> H.query (Call.T S A X).point

/-- I = BLAKE2b-512(message label || R || public key || M). -/
def Hashes.I (H : Hashes m) (R : Node) (pk : PublicKey) (M : Bytes) : m Digest512 :=
  H.query (Call.I R pk M).point

/-- D = BLAKE2b-512(digest label || R || S || I || four zero bytes). -/
def Hashes.D (H : Hashes m) (R S : Node) (digestI : Digest512) : m Digest512 :=
  H.query (Call.D R S digestI).point

/-- BLAKE2b-512(P). -/
def Hashes.paramHash (H : Hashes m) : m Digest512 :=
  H.query Call.paramHash.point

/-- first20(BLAKE2b-512(key = K, key label || mode byte || role byte || BLAKE2b-512(P))): the seed
derivation of spec section 4 with the role byte `role`. The specification uses the role bytes 0
and 1, through `MasterKey.skSeed` and `MasterKey.skPrf`. -/
def Hashes.seed (H : Hashes m) (K : MasterKey) (mode : Mode) (role : UInt8) (hashP : Digest512) :
    m Node :=
  first20 <$> H.query (Call.seed K mode role hashP).point

/-- **SK.seed**: the seed derivation from `K` with role byte 0 (spec section 4). Every one-time
secret and every FORS secret comes from it. -/
abbrev MasterKey.skSeed (H : Hashes m) (K : MasterKey) (mode : Mode) (hashP : Digest512) : m Node :=
  H.seed K mode 0 hashP

/-- **SK.prf**: the seed derivation from `K` with role byte 1 (spec section 4). The randomizer
and the derived siblings come from it. -/
abbrev MasterKey.skPrf (H : Hashes m) (K : MasterKey) (mode : Mode) (hashP : Digest512) : m Node :=
  H.seed K mode 1 hashP

/-- R = first20(BLAKE2b-512(key = SK.prf, S || message label || M || be32(c))) (spec section 5,
step 1). -/
def Hashes.randomizer (H : Hashes m) (prf S : Node) (M : Bytes) (c : UInt32) : m Node :=
  first20 <$> H.query (Call.randomizer prf S M c).point

/-- first20(BLAKE2b-512(key = SK.prf, S || derived sibling label || A)) (spec section 4,
item 3). -/
def Hashes.sibling (H : Hashes m) (prf S : Node) (A : Address) : m Node :=
  first20 <$> H.query (Call.sibling prf S A).point

/-! ## BLAKE2 -/

/-- The four primitives as RFC 7693 BLAKE2 with default parameters (spec section 3): a 32-byte
BLAKE2s digest cut to its first 20 bytes, and a 64-byte BLAKE2b digest, unkeyed or keyed. -/
def Hashes.blake2 : Hashes Id where
  query
    | .blake2s input =>
      let digest := Blake2.blake2s 32 #[] input
      pure (Vector.ofFn fun i : Fin 20 => digest[i])
    | .blake2b input => pure (Blake2.blake2b 64 #[] input)
    | .blake2bKey40 key input => pure (Blake2.blake2b 64 key.toArray input)
    | .blake2bKey20 key input => pure (Blake2.blake2b 64 key.toArray input)

end Surface.Spec
