import Surface.Spec.Address
import Surface.Blake2

/-!
# Hash roles

The structure `Hashes m` and the roles F, H, T, G and the keyed derivations, generic in the monad
`m`.

Plan: `fv/plans/layout.md`, `fv/plans/assumptions.md` (the random-oracle declaration); spec
section 3.

- `Hashes m` holds the four hash primitives. Each takes exactly the byte string that the
  specification hashes.
- `Point` is one evaluation of a primitive: the primitive, its key where it has one, and the input
  bytes.
- `Call` and `Call.point` are the table "Separate inputs for separate roles" of spec section 3:
  the ten calls with their arguments, and the point each one evaluates.
- `Hashes.F` to `Hashes.sibling` are the ten calls as functions. Every hash of the specification
  is one of them.
- `Hashes.blake2` is the instance with BLAKE2 (RFC 7693), in the monad `Id`.
-/

namespace Surface.Spec

variable {m : Type → Type}

/-! ## The four primitives -/

/-- The four hash primitives of the specification, with results in the monad `m`. -/
structure Hashes (m : Type → Type) where
  /-- Unkeyed BLAKE2s-256, truncated to the first 20 bytes of the digest. -/
  blake2s : Bytes → m Node
  /-- Unkeyed BLAKE2b-512. -/
  blake2b : Bytes → m (Vector UInt8 64)
  /-- BLAKE2b-512 with a 40-byte key. -/
  blake2bKey40 : Vector UInt8 40 → Bytes → m (Vector UInt8 64)
  /-- BLAKE2b-512 with a 20-byte key. -/
  blake2bKey20 : Node → Bytes → m (Vector UInt8 64)

/-- One evaluation of a primitive: the primitive, the key where it has one, and the exact input
bytes. -/
inductive Point where
  | blake2s (input : Bytes)
  | blake2b (input : Bytes)
  | blake2bKey40 (key : Vector UInt8 40) (input : Bytes)
  | blake2bKey20 (key : Node) (input : Bytes)
  deriving DecidableEq

/-- The type of the result at a point. -/
def Point.Out : Point → Type
  | .blake2s _ => Node
  | .blake2b _ => Vector UInt8 64
  | .blake2bKey40 _ _ => Vector UInt8 64
  | .blake2bKey20 _ _ => Vector UInt8 64

/-- Evaluates the primitive of a point. -/
def Hashes.query (H : Hashes m) : (point : Point) → m point.Out
  | .blake2s input => H.blake2s input
  | .blake2b input => H.blake2b input
  | .blake2bKey40 key input => H.blake2bKey40 key input
  | .blake2bKey20 key input => H.blake2bKey20 key input

/-! ## The table of calls (spec section 3, "Separate inputs for separate roles") -/

/-- A public key: the public seed `S` and the root `PK.root` of the top tree. -/
structure PublicKey where
  S : Node
  root : Node
  deriving DecidableEq

/-- The 40 bytes `S || PK.root`. -/
def PublicKey.encode (pk : PublicKey) : Bytes := pk.S.toArray ++ pk.root.toArray

/-- Which secret a seed derivation gives (spec section 4). -/
inductive SeedRole where
  /-- Role 0: SK.seed. -/
  | seed
  /-- Role 1: SK.prf. -/
  | prf
  deriving DecidableEq, Repr

/-- The role byte. -/
def SeedRole.byte : SeedRole → UInt8
  | .seed => 0
  | .prf => 1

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
  | D (R : Node) (S : Node) (digestI : Vector UInt8 64)
  /-- Parameter hash. -/
  | paramHash
  /-- Secret seeds, from the secret `K` and the parameter hash `hashP`. -/
  | seed (K : Vector UInt8 40) (mode : Mode) (role : SeedRole) (hashP : Vector UInt8 64)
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
    .blake2bKey40 K (keyLabel ++ #[mode.byte, role.byte] ++ hashP.toArray)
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
def Hashes.I (H : Hashes m) (R : Node) (pk : PublicKey) (M : Bytes) : m (Vector UInt8 64) :=
  H.query (Call.I R pk M).point

/-- D = BLAKE2b-512(digest label || R || S || I || four zero bytes). -/
def Hashes.D (H : Hashes m) (R S : Node) (digestI : Vector UInt8 64) : m (Vector UInt8 64) :=
  H.query (Call.D R S digestI).point

/-- BLAKE2b-512(P). -/
def Hashes.paramHash (H : Hashes m) : m (Vector UInt8 64) :=
  H.query Call.paramHash.point

/-- first20(BLAKE2b-512(key = K, key label || mode byte || role byte || BLAKE2b-512(P))): SK.seed
for role 0 and SK.prf for role 1 (spec section 4). -/
def Hashes.seed (H : Hashes m) (K : Vector UInt8 40) (mode : Mode) (role : SeedRole)
    (hashP : Vector UInt8 64) : m Node :=
  first20 <$> H.query (Call.seed K mode role hashP).point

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
  blake2s input :=
    let digest := Blake2.blake2s 32 #[] input
    pure (Vector.ofFn fun i : Fin 20 => digest[i])
  blake2b input := pure (Blake2.blake2b 64 #[] input)
  blake2bKey40 key input := pure (Blake2.blake2b 64 key.toArray input)
  blake2bKey20 key input := pure (Blake2.blake2b 64 key.toArray input)

end Surface.Spec
