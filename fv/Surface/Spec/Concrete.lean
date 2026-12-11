import Surface.Spec.KeyGen
import Surface.Spec.Sign
import Surface.Spec.Trace

/-!
# The scheme with BLAKE2

Key generation, signing and verification with the primitives `Hashes.blake2`. These are the
functions that implementations are compared with and that produce the test vectors. Each is the
generic function in the monad `Id`, taken out of the monad with `Id.run`.

Plan: `fv/plans/layout.md`; `fv/plans/rust-refinement.md`.

- The executable `vectors` (`Vectors.lean`) computes `vectors/kat.json` from `keyGen`,
  `signDetail` and `verify`, and CI checks that the file equals it byte for byte.
- The refinement statements of `fv/Refinement/` are stated against these functions:
  `VerifyRefines` against `verify`, and the signer statements against `sign` and `keyGen`.
- The security games run the same generic functions with oracles instead of BLAKE2
  (`Surface/Games.lean`), so the scheme that is tested and refined is the scheme that is
  attacked.
-/

namespace Surface.Spec.Concrete

/-- Key generation (spec section 4). -/
def keyGen (K : MasterKey) (S : Node) (mode : Mode) : SecretKey :=
  (Spec.keyGen Hashes.blake2 K S mode).run

/-- Signing with the intermediate values (spec section 5). -/
def signDetail (sk : SecretKey) (M : Bytes) : Option SignDetail :=
  (Spec.signDetail Hashes.blake2 sk M).run

/-- Signing (spec section 5). -/
def sign (sk : SecretKey) (M : Bytes) : Option Signature :=
  (Spec.sign Hashes.blake2 sk M).run

/-- Verification (spec section 6). -/
def verify (pk M sig : Bytes) : Bool :=
  (Spec.verify Hashes.blake2 pk M sig).run

/-- Verification with its trace. -/
def verifyTrace (pk M sig : Bytes) : Bool × Array Query :=
  (Spec.verifyTrace Hashes.blake2 pk M sig).run

end Surface.Spec.Concrete
