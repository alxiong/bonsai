import Surface.Spec.Hash

/-!
# Message digest

The two-stage digest D(I(·)), and the FORS indices and position J read from it. The randomizer
that the digest takes is the call `Hashes.randomizer`.

Plan: spec section 3 ("Message digest"); the bit layout is spec section 1.2.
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
