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
def isLeadingBitZero (G : Node) : Bool := bits G.toArray 0 leadingZeroBits == 0

/-- Digit `i` of G: bits `[1 + 3i, 4 + 3i)`, most significant first. -/
def digit (G : Node) (i : Nat) : Nat := bits G.toArray (leadingZeroBits + digitBits * i) digitBits

/-- The 53 digits of G: bits [1, 160) in order, three bits each. -/
def digits (G : Node) : Vector Nat chains := Vector.ofFn fun i => digit G i

/-- The two conditions on a digit hash: the leading bit is zero and the digits sum to 232. -/
def qualifies (G : Node) : Bool := isLeadingBitZero G && (digits G).sum == digitSum

/-! ## Chains and the one-time public key (spec section 4, item 2) -/

/-- The value at step `stop` of chain `index` of the one-time key at `p`, from the value `X` at
step `start`. Step `s` applies F with type 0 and words (leaf, index, s). For `stop ≤ start` the
result is `X`.

A toy one-time key with 4 chains of 3 steps (Bonsai has 53 chains of 7 steps):

```
            step 0           step 1           step 2           step 3
chain 0     secret ---F---> value ---F---> value ---F---> end
                 (leaf,0,0)      (leaf,0,1)      (leaf,0,2)
chain 1     secret ---F---> value ---F---> value ---F---> end
chain 2     secret ---F--->   X   ---F---> value ---F---> result
                              (leaf,2,1)      (leaf,2,2)
chain 3     secret ---F---> value ---F---> value ---F---> end
```

- `index` is the row: the chain, 0 to 3 here.
- Each chain has one value at each step. The value at step 0 is the secret of the chain, and the
  value at the last step, 3 here and `chainSteps` in Bonsai, is the chain end.
- An arrow is one application of F. The arrow that leaves step `s` has the address words
  (leaf, index, s), so every arrow of the key has its own address.
- `X` is the value at step `start` and the result is the value at step `stop`. The marked call is
  `chain H S p 2 X 1 3`: it applies F at (leaf, 2, 1) and then at (leaf, 2, 2).

Key generation runs every chain from step 0 to the last step. A signature reveals the value at
the step given by a digit, and the verifier runs the chain from that step to the last step. -/
def chain (H : Hashes m) (S : Node) (p : Position) (index : Nat) (X : Node) (start stop : Nat) :
    m Node :=
  (List.range' start (stop - start)).foldlM (fun value s => H.F S (p.chainStep index s) value) X

/-- The public key of the one-time key at `p`, from its 53 chain ends in order: T at type 1. It is
a leaf of the hypertree.

In the toy key with 4 chains of 3 steps:

```
chain 0     secret --F--> value --F--> value --F--> end 0 --+
chain 1     secret --F--> value --F--> value --F--> end 1 --+
chain 2     secret --F--> value --F--> value --F--> end 2 --+--T--> public key
chain 3     secret --F--> value --F--> value --F--> end 3 --+
```

`ends[i]` is the end of chain `i`. One call of T, at the address of type 1 with words
(leaf, 0, 0), hashes the ends in the order of their chains. -/
def otsPublicKey (H : Hashes m) (S : Node) (p : Position) (ends : Vector Node chains) : m Node :=
  H.T S p.otsPublicKey ends.toArray

end Surface.Spec
