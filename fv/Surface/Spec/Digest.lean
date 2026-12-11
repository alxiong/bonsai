import Surface.Spec.Hash

/-!
# Message digest

The two-stage digest D(I(·)), and the FORS indices and position J read from it. The randomizer
that the digest takes is the call `Hashes.randomizer`.

Plan: spec section 3 ("Message digest"); the bit layout is spec section 1.2.

The digest decides what a signature reveals: which FORS instance signs (the position J) and
which leaf of each of its eighteen trees is opened (the FORS indices).

- `messageDigest` is I = BLAKE2b-512(message label || R || public key || M), then
  D = BLAKE2b-512(digest label || R || S || I || four zero bytes). The two stages start with
  different labels, so they never share an input. The randomizer comes before the message, and
  the public key enters I, so a digest depends on the key and on a randomizer that the signer
  keys with SK.prf. There is no pre-hash of M.
- `forsIndices` and `positionJ` read the first 212 bits of D, most significant bit first within
  each byte:

```
    |<------------ 180 bits ------------>|<----- 32 bits ----->|
    +-------+-------+-- ... --+----------+---------------------+---------
    |  i_0  |  i_1  |         |   i_17   |          J          | unused
    +-------+-------+-- ... --+----------+---------------------+---------
    0       10      20        170        180                   212
```

Bits 212 to 511 are unused: there is no grinding field (`grindBits` is 0).

Signing computes the digest of each randomizer candidate (`randomizerCandidate` in `Sign.lean`),
and verification the digest of the randomizer in the signature (`verifySignature` in
`Verify.lean`). The notion ITSR of `Surface/Notions.lean` is stated for this digest.
-/

namespace Surface.Spec

variable {m : Type → Type} [Monad m]

/-- The message digest D of the randomizer `R`, the public key and the message `M`:
I = BLAKE2b-512(message label || R || public key || M), then
D = BLAKE2b-512(digest label || R || S || I || four zero bytes). -/
def messageDigest (H : Hashes m) (R : Node) (pk : PublicKey) (M : Bytes) : m Digest512 := do
  let digestI ← H.I R pk M
  H.D R pk.S digestI

/-- Eighteen FORS indices, one for each FORS tree: index `t` selects a leaf of FORS tree `t`. -/
abbrev ForsIndices := Vector Nat forsTrees

/-- The eighteen FORS indices: bits [0, 180) of D, ten bits each. Index `t` selects a leaf of
FORS tree `t`. -/
def forsIndices (D : Digest512) : ForsIndices :=
  Vector.ofFn fun t => bits D.toArray (forsHeight * t) forsHeight

/-- The hypertree position J: bits [180, 212) of D. -/
def positionJ (D : Digest512) : HypertreeIndex :=
  (bits D.toArray (forsTrees * forsHeight) 32).toUInt32

end Surface.Spec
