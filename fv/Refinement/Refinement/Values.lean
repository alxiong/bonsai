import Extracted.Types
import Refinement.Bytes
import Surface.Spec.KeyGen

/-!
# Values

The values of the Aeneas model as values of `Surface.Spec`, for the statements of the signer
refinement (`Refinement/SignerStatement.lean`):

- `node`: a Rust `[u8; 20]` as a `Node`;
- `u32`: a Rust `u32` as a `UInt32`;
- `positionOf`: a Rust `Position` with a layer below 3 as a `Position`;
- `modeOf`: a Rust `KeyMode` as a `Mode`;
- `seedsOf`: the mode, the public seed and the two secret seeds of a Rust `SigningKey` as
  `Seeds`;
- `secretKeyOf`: a Rust `SigningKey` as a `SecretKey`;
- `secretOf`: a Rust `[u8; 40]` as the 40-byte secret `K` of key generation.

The proofs use the same definitions.
-/

namespace Refinement

open Aeneas.Std (U8 U32 Usize)
open Refinement.Bytes
open Surface.Spec
open zpq_blake2_160

/-- A Rust node as a specification node. -/
def node (a : Aeneas.Std.Array U8 20#usize) : Node := ⟨ofArray a, size_ofArray a⟩

/-- A Rust `u32` as a `UInt32`. -/
def u32 (x : U32) : UInt32 := UInt32.ofBitVec x.bv

/-- A Rust position whose layer is 0, 1 or 2 as a specification position: the same layer, tree
and leaf. -/
def positionOf (key : hash.Position) (h : key.layer.val < 3) : Position :=
  { layer := ⟨key.layer.val, h⟩, tree := u32 key.tree, leaf := u32 key.leaf }

/-- A Rust key mode as a mode. -/
def modeOf : sign.KeyMode → Mode
  | .Regular => .regular
  | .Custody => .custody

/-- The seeds of a Rust signing key: its mode, the public seed of its hashes, SK.seed and
SK.prf. -/
def seedsOf (signer : sign.SigningKey) : Seeds :=
  { mode := modeOf signer.mode
    S := node signer.hashes.pk_seed
    skSeed := node signer.sk_seed
    skPrf := node signer.sk_prf }

/-- A Rust signing key as a secret key of the specification: its seeds, and `PK.root` from the
last 20 bytes of its public key. -/
def secretKeyOf (signer : sign.SigningKey) : SecretKey :=
  { toSeeds := seedsOf signer, root := nodeAt (ofArray signer.public_key) 20 }

/-- A Rust `[u8; 40]` as the 40-byte secret `K` of key generation: the same bytes. -/
def secretOf (a : Aeneas.Std.Array U8 40#usize) : Vector UInt8 40 := ⟨ofArray a, size_ofArray a⟩

end Refinement
