import Surface.Spec.Sign
import Surface.Spec.Trace

/-!
# The scheme with BLAKE2

Key generation, signing and verification with the primitives `Hashes.blake2`. These are the
functions that implementations are compared with and that produce the test vectors.

Plan: `fv/plans/layout.md`; `fv/plans/rust-refinement.md`.
-/

namespace Surface.Spec.Concrete

/-- Key generation (spec section 4). -/
def keyGen (K : Vector UInt8 40) (S : Node) (mode : Mode) : SecretKey :=
  Spec.keyGen Hashes.blake2 K S mode

/-- Signing with the intermediate values (spec section 5). -/
def signDetail (sk : SecretKey) (M : Bytes) : Option SignDetail :=
  Spec.signDetail Hashes.blake2 sk M

/-- Signing (spec section 5). -/
def sign (sk : SecretKey) (M : Bytes) : Option Signature :=
  Spec.sign Hashes.blake2 sk M

/-- Verification (spec section 6). -/
def verify (pk M sig : Bytes) : Bool :=
  Spec.verify Hashes.blake2 pk M sig

/-- Verification with its trace. -/
def verifyTrace (pk M sig : Bytes) : Bool × Array Query :=
  Spec.verifyTrace Hashes.blake2 pk M sig

end Surface.Spec.Concrete
