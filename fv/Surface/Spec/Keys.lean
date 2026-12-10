import Surface.Spec.Hash

/-!
# Signing keys

What the signer holds: the seeds that every node of a key is computed from, and the signing key.

Plan: spec section 1.1; spec section 4.

`Seeds` is the mode, the public seed S and the two secrets SK.seed and SK.prf. FORS, the one-time
signatures and the trees compute every secret and every node of a key from it, so their files
import this one. `SecretKey` adds `PK.root`. `keyGen` (`KeyGen.lean`) computes both from the
40-byte secret K, which is `MasterKey` (`Hash.lean`); the public key is `PublicKey` (`Hash.lean`).
-/

namespace Surface.Spec

/-- What every node of a key is computed from: the mode, the public seed `S` and the two derived
secrets SK.seed and SK.prf. -/
structure Seeds where
  mode : Mode
  S : Node
  skSeed : Node
  skPrf : Node
  deriving DecidableEq

/-- A signing key: the seeds and `PK.root`. -/
structure SecretKey extends Seeds where
  root : Node
  deriving DecidableEq

/-- The public key `S || PK.root` of a signing key. -/
def SecretKey.publicKey (sk : SecretKey) : PublicKey := { S := sk.S, root := sk.root }

end Surface.Spec
