import Surface.Spec.Bytes

/-!
# Parameters

Constants, labels, the parameter block P, and the sizes and offsets of the signature layout.

Plan: `fv/plans/layout.md`; spec sections 2, 4 and 7.

This file is the parameter table of spec section 2 in Lean, and the one place where the numbers
of the scheme are written. The other files name them: the types of the specification use
`forsHeight`, `forsTrees`, `chains` and `numLayers` for 10, 18, 53 and 3, so a reviewer compares
them with the table by reading the names.

- **Parameters.** The FORS shape (`forsTrees` trees of height `forsHeight`), the heights of the
  three XMSS layers (`height`: 8, 8 and 16 from the bottom, 32 levels in all), the heights that a
  regular key builds (`liveHeight`: 7, 7 and 9), and the one-time signature: `chains` digits of
  `digitBits` bits (base 8), `chainSteps` steps per chain, the digit sum `digitSum` and
  `leadingZeroBits` leading zero bits of the digit hash, and a counter of `counterBytes` bytes.
  `grindBits` is 0: the digest has no grinding field. Layer 0 is the bottom layer and layer 2
  the top, as in spec section 3.
- **Labels.** The five ASCII labels of spec section 2, and the name of the binary parent hash,
  which only P records. Each label starts an input of a hash role or follows the public seed in
  it (`Call.point` in `Hash.lean`), which keeps the inputs of different roles apart.
- **Key modes.** `Mode` is regular or custody (spec section 1.4). A custody key builds full trees
  and signs at every position; a regular key builds a slice of each tree and signs only at the
  live positions (`Pruning.lean`). Its byte enters the seed derivation (`Hash.lean`), so one
  secret K gives unrelated keys in the two modes.
- **The parameter block P** (spec section 4), 182 bytes: every parameter and label that decides
  which node a one-time key signs and which digits it reveals. Key generation hashes P into both
  secret seeds (`KeyGen.lean`), so a change of any of these values gives unrelated keys.
- **Sizes and offsets** (spec sections 2 and 7): the bytes of a public key, of the parts of a
  signature and of a whole signature (7,812 bytes), and the offset of each field. Each is an
  expression in the parameters, and its docstring gives the number. `Signature.lean` reads and
  writes the fields at these offsets.

The theorems about these values (the size sum and the offset table of spec section 7) are stated
outside `Surface/Spec`, in `Bonsai/Sizes.lean`, as the lemmas named `_val` and `offset_table`.
-/

namespace Surface.Spec

/-! ## Parameters (spec section 2) -/

/-- Node, secret and seed size in bytes. -/
abbrev nodeBytes : Nat := 20

/-- Number of FORS trees, `k`. -/
abbrev forsTrees : Nat := 18

/-- Height of each FORS tree, `a`. -/
abbrev forsHeight : Nat := 10

/-- Grinding bits. -/
abbrev grindBits : Nat := 0

/-- Number of hypertree layers, `d`. -/
abbrev numLayers : Nat := 3

/-- Height of the XMSS trees at each layer. Layer 0 is the bottom layer and layer 2 the top. -/
abbrev height : Fin numLayers → Nat
  | 0 => 8
  | 1 => 8
  | 2 => 16

/-- Height of the subtree that a regular key builds in each tree of a layer: 128, 128 and 512
leaves. -/
abbrev liveHeight : Fin numLayers → Nat
  | 0 => 7
  | 1 => 7
  | 2 => 9

/-- Bits per one-time-signature digit: the base is `w = 8`. -/
abbrev digitBits : Nat := 3

/-- Chains, and digits, per one-time signature. -/
abbrev chains : Nat := 53

/-- Steps in a chain, and the largest digit. -/
abbrev chainSteps : Nat := 7

/-- Required sum of the 53 digits. -/
abbrev digitSum : Nat := 232

/-- Leading bits of the digit hash that must be zero. -/
abbrev leadingZeroBits : Nat := 1

/-- Bytes of the counter of a one-time signature. -/
abbrev counterBytes : Nat := 4

/-- Message label: starts the first digest stage and follows `S` in the randomizer. -/
def messageLabel : Bytes := ascii "ZPQ-B2SB-160/FORS/v1"

/-- Digest label: starts the second digest stage. -/
def digestLabel : Bytes := ascii "ZPQ-B2SB-160/DGST/v1"

/-- Digit label: starts the digit hash. -/
def digitLabel : Bytes := ascii "ZPQ-B2SB-160/WOTS/v1"

/-- Derived sibling label. -/
def siblingLabel : Bytes := ascii "ZPQ-B2SB-160/pruned-node/v1"

/-- Key label: starts the derivation of SK.seed and SK.prf. -/
def keyLabel : Bytes := ascii "ZPQ-B2SB-160/key/v1"

/-- Name of the binary parent hash, as recorded in the parameter block. -/
def parentHashName : Bytes := ascii "BLAKE2s-256"

/-! ## Key modes (spec sections 1.4 and 4) -/

/-- The mode of a key. A regular key builds a slice of each tree and a custody key builds the
full trees. -/
inductive Mode where
  | regular
  | custody
  deriving DecidableEq, Repr

/-- The mode byte: regular is 0 and custody is 1 (spec section 4). -/
def Mode.byte : Mode → UInt8
  | .regular => 0
  | .custody => 1

/-! ## The parameter block P (spec section 4) -/

/-- An integer field of P: `be32` of the value. -/
def paramInt (value : Nat) : Bytes := be32 value.toUInt32

/-- A label field of P: the `be32` length of the label, then its bytes. -/
def paramLabel (label : Bytes) : Bytes := paramInt label.size ++ label

/-- The parameter block P, 182 bytes: the fields of the table in spec section 4, in order.
Heights are listed bottom layer first. -/
def parameterBlock : Bytes :=
  paramInt nodeBytes
    ++ paramInt forsTrees
    ++ paramInt forsHeight
    ++ paramInt grindBits
    ++ paramInt numLayers
    ++ paramInt (height 0) ++ paramInt (liveHeight 0)
    ++ paramInt (height 1) ++ paramInt (liveHeight 1)
    ++ paramInt (height 2) ++ paramInt (liveHeight 2)
    ++ paramInt digitBits
    ++ paramInt chains
    ++ paramInt digitSum
    ++ paramInt leadingZeroBits
    ++ paramInt counterBytes
    ++ paramLabel messageLabel
    ++ paramLabel digestLabel
    ++ paramLabel digitLabel
    ++ paramLabel siblingLabel
    ++ paramLabel parentHashName

/-! ## Sizes (spec section 2) and signature layout (spec section 7)

Every size and offset is an expression in the parameters above. The docstrings give the resulting
numbers, which are the numbers of the tables in spec sections 2 and 7. -/

/-- Bytes of a public key, `S || PK.root`: 40 bytes. -/
def publicKeyBytes : Nat := 2 * nodeBytes

/-- Bytes of one FORS proof, a secret and ten siblings: 220 bytes. -/
def forsProofBytes : Nat := (1 + forsHeight) * nodeBytes

/-- Bytes of one one-time signature, the counter and 53 chain values: 1,064 bytes. -/
def otsBytes : Nat := counterBytes + chains * nodeBytes

/-- Bytes of the part of a signature for one layer, a one-time signature and one sibling for each
level of the tree: 1,224 bytes in layers 0 and 1, and 1,384 bytes in layer 2. -/
def layerBytes (layer : Fin numLayers) : Nat := otsBytes + height layer * nodeBytes

/-- Bytes of a signature, `20 + 18 × 220 + 3 × 1,064 + 32 × 20`: 7,812 bytes. The parts are the
randomizer R, the FORS proofs, the one-time signatures and the 32 siblings of the three
authentication paths. -/
def signatureBytes : Nat :=
  nodeBytes + forsTrees * forsProofBytes + numLayers * otsBytes
    + (height 0 + height 1 + height 2) * nodeBytes

/-- Offset of the randomizer R in a signature: 0. -/
def offsetR : Nat := 0

/-- Offset of the eighteen FORS proofs in a signature: 20. They follow R. -/
def offsetFors : Nat := offsetR + nodeBytes

/-- Offset of the counter of each layer in a signature: 3,980, 5,204 and 6,428. Layer 0 follows
the FORS proofs, and each later layer follows the layer below it. The 53 chain values follow the
counter. -/
def offsetOts : Fin numLayers → Nat
  | 0 => offsetFors + forsTrees * forsProofBytes
  | 1 => offsetFors + forsTrees * forsProofBytes + layerBytes 0
  | 2 => offsetFors + forsTrees * forsProofBytes + layerBytes 0 + layerBytes 1

/-- Offset of the authentication path of each layer in a signature: 5,044, 6,268 and 7,492. The
path follows the one-time signature of its layer. -/
def offsetPath (layer : Fin numLayers) : Nat := offsetOts layer + otsBytes

end Surface.Spec
