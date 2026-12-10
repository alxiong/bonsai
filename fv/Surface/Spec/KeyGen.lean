import Surface.Spec.Verify
import Surface.Spec.Xmss

/-!
# Key generation

Seed derivation from the master key K, and the signing key with its public key, in both key
modes.

Plan: spec section 4.

Key generation takes three inputs with types of their own: the 40-byte secret `K : MasterKey`, the
public seed `S : Node` and the `Mode`. `deriveSeeds` gives SK.seed and SK.prf, and `Seeds`
(`Keys.lean`) holds them with `S` and the mode: everything that a node of the key is computed
from. `keyGen` adds `PK.root`, the root of the top tree.

The nodes of a key are defined with their components: the one-time secrets and public keys in
`Wots.lean` (items 1 and 2), and the trees with their authentication paths in `Xmss.lean`
(item 3). Signing uses the same definitions for the trees it builds.
-/

namespace Surface.Spec

variable {m : Type → Type} [Monad m]

/-- SK.seed and SK.prf from the 40-byte secret `K` and the mode:
first20(BLAKE2b-512(key = K, key label || mode byte || role byte || BLAKE2b-512(P))) for role
bytes 0 and 1. -/
def deriveSeeds (H : Hashes m) (K : MasterKey) (mode : Mode) : m (Node × Node) := do
  let hashP ← H.paramHash
  let skSeed ← K.skSeed H mode hashP
  let skPrf ← K.skPrf H mode hashP
  return (skSeed, skPrf)

/-- Key generation from the 40-byte secret `K`, the public seed `S` and the mode. `PK.root` is
the root of the top tree: layer 2, tree 0. -/
def keyGen (H : Hashes m) (K : MasterKey) (S : Node) (mode : Mode) : m SecretKey := do
  let (skSeed, skPrf) ← deriveSeeds H K mode
  let k : Seeds := { mode, S, skSeed, skPrf }
  let root ← xmssRoot H k 2 0
  return { k with root }

end Surface.Spec
