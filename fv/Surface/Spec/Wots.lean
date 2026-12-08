import Surface.Spec.Hash

/-!
# One-time signature (WOTS+C)

The digit hash and its digits, chain steps, and the one-time public key computed from chain ends.
Key generation, signing and verification all use these definitions.

Plan: spec section 3 ("Digits"), spec section 4 (item 2), spec section 6 (step 4).
-/

namespace Surface.Spec

variable {m : Type → Type} [Monad m]

/-! ## Digits (spec section 3) -/

/-- The digit hash G of the node `V` and the counter `c`, for the one-time key at `p`. Its address
has type 0 and words (leaf, 0, 0). -/
def digitHash (H : Hashes m) (S : Node) (p : Position) (V : Node) (c : UInt32) : m Node :=
  H.G S p.digitHash V c

/-- Whether the most significant bit of G is zero. -/
def leadingBitZero (G : Node) : Bool := bits G.toArray 0 leadingZeroBits == 0

/-- Digit `i` of G: bits `[1 + 3i, 4 + 3i)`, most significant first. -/
def digit (G : Node) (i : Nat) : Nat := bits G.toArray (leadingZeroBits + digitBits * i) digitBits

/-- The 53 digits of G: bits [1, 160) in order, three bits each. -/
def digits (G : Node) : Vector Nat 53 := Vector.ofFn fun i => digit G i

/-- The two conditions on a digit hash: the leading bit is zero and the digits sum to 232. -/
def qualifies (G : Node) : Bool := leadingBitZero G && (digits G).sum == digitSum

/-! ## Chains and the one-time public key (spec section 4, item 2) -/

/-- The value at step `stop` of chain `index` of the one-time key at `p`, from the value `X` at
step `start`. Step `s` applies F with type 0 and words (leaf, index, s). For `stop ≤ start` the
result is `X`. -/
def chain (H : Hashes m) (S : Node) (p : Position) (index : Nat) (X : Node) (start stop : Nat) :
    m Node :=
  (List.range' start (stop - start)).foldlM (fun value s => H.F S (p.chainStep index s) value) X

/-- The public key of the one-time key at `p`, from its 53 chain ends in order: T at type 1. It is
a leaf of the hypertree. -/
def otsPublicKey (H : Hashes m) (S : Node) (p : Position) (ends : Vector Node 53) : m Node :=
  H.T S p.otsPublicKey ends.toArray

end Surface.Spec
