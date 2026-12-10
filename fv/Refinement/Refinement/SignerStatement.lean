import Extracted.Funs
import Refinement.Bytes
import Refinement.Values
import Surface.Spec.Concrete

/-!
# Statements of the signer refinement

Plan: `fv/plans/rust-refinement.md`, signer invariants (RB-SIGN).

This file holds statements only. They are about the Lean model of the Rust signer that Aeneas
generates (`Extracted/Funs.lean`) and the signer of the specification, `Surface/Spec/Sign.lean`,
with the primitives `Hashes.blake2`.

- `CounterRefines` (OTS2): `wots::smallest_counter` computes `otsCounter`.
  `Refinement/Search.lean` proves it as `counter_refines`.
- `DigitSumRefines`: `wots::sum_of_digits` and `wots::digits_from_words` compute the digit sum
  and the digits of the specification. `Refinement/Search.lean` proves it as
  `digit_sum_refines`.
- `SignedNodeRefines` (OTS1): `sign::fors_sign` and `sign::tree` compute `signedNode`, the node
  that a one-time key signs. `Refinement/SignedNode.lean` proves it as `signed_node_refines`.
- `SignRefines`: `sign::sign_honest`, which writes the signature of `SigningKey::sign`, computes
  `Surface.Spec.Concrete.sign`, for every key that satisfies `KeyBuilt`.
  `Refinement/Sign.lean` proves it as `sign_refines`.
- `SignEncodes`: the bytes that `sign::sign_honest` writes are `Signature.encode` of that
  signature. `Refinement/Encode.lean` proves it as `sign_encodes`.
- `KeyBuildRefines`: the key that `SigningKey::build` assembles from the derived seeds, with
  `sign::with_seeds` and `sign::prepare_top`, satisfies `KeyBuilt` and is the key of the
  specification's `keyGen`. `Refinement/KeyBuild.lean` proves it as `key_build_refines`.
- `LeafChunksRefine`: the chunks that the threads of a custody build fill with
  `SigningKey::fill_leaves` hold the leaves that one call on all of them writes.
  `Refinement/LeafChunks.lean` proves it as `leaf_chunks_refine`.
- `KeyGenRefines`: `sign::key_gen`, which generates the key of `SigningKey::build` from the
  40-byte secret, returns a key that satisfies `KeyBuilt`, is the key of the specification's
  `keyGen` and has its public key, and leaves every secret slot it is given zeroed.
  `Refinement/KeyGen.lean` proves it as `key_gen_refines`.
- `SignerRefines`: the signer from the secret to the signature. For every secret, public seed,
  mode and message, `sign::sign_honest` on the key of `sign::key_gen` writes the encoding of the
  specification's signature by the key of `keyGen`. `Refinement/KeyGen.lean` proves it as
  `signer_refines`.

A model returns `ok v`, `fail e` (a panic or an arithmetic overflow) or `div` (divergence).
`node`, `u32`, `positionOf` and `seedsOf` (`Refinement/Values.lean`) read a Rust node, word,
position and signing key as values of the specification.
-/

namespace Refinement

open Aeneas.Std (U8 U32 Usize Result Error)
open Aeneas.Std (alloc.vec.Vec)
open Refinement.Bytes
open Surface.Spec
open zpq_blake2_160

/-! ## The counter of a one-time signature -/

/-- The Rust search for the counter of a one-time signature computes the search of the
specification, for every public seed, every position with a layer below 3 and every signed node.

`zpq_blake2_160.wots.smallest_counter` is the Lean model of `wots::smallest_counter` in
`src/wots.rs`, which the signer calls once for each layer of a signature. `otsCounter` is the
smallest-counter search of spec section 5 over the counters 0 to 2^32 − 1.

- If the specification finds the counter `c` with the digits `ds`, the Rust function returns that
  counter and those 53 digits.
- If the specification's search is exhausted, the Rust function panics: the model is the failed
  `assert!(counter < u32::MAX, "one-time counter exhausted")`.

In both cases the Rust function neither overflows nor diverges. -/
def CounterRefines : Prop :=
  ∀ (seed : Aeneas.Std.Array U8 20#usize) (key : hash.Position)
    (message : Aeneas.Std.Array U8 20#usize) (h : key.layer.val < 3),
    match (otsCounter Hashes.blake2 (node seed) (positionOf key h) (node message)).run with
    | some (c, ds) =>
      ∃ counter digits, wots.smallest_counter seed key message = Result.ok (counter, digits) ∧
        u32 counter = c ∧ digits.val.map (·.val) = ds.toList
    | none => wots.smallest_counter seed key message = Result.fail Error.assertionFailure

/-! ## The digit sum from masks and population counts -/

/-- The 20 bytes that five Rust words hold, each word big-endian: bytes `4i` to `4i + 3` are
`be32` of word `i`. -/
def wordsNode (words : Aeneas.Std.Array U32 5#usize) : Node :=
  Vector.ofFn fun i : Fin 20 => (be32 (u32 words.val[i.val / 4]!))[i.val % 4]!

/-- The digit sum and the digits that the counter search reads from five words are those of the
specification, for every value of the words.

`zpq_blake2_160.wots.sum_of_digits` is the Lean model of `wots::sum_of_digits` in `src/wots.rs`,
which adds the digits as a weighted count of the set bits under three masks, with the population
count `wots::count_ones`. `zpq_blake2_160.wots.digits_from_words` is the model of
`wots::digits_from_words`. `digits` are the 53 three-bit digits of a digit hash (spec section 3),
here of the 20 bytes `wordsNode words`. -/
def DigitSumRefines : Prop :=
  ∀ words : Aeneas.Std.Array U32 5#usize,
    (∃ sum, wots.sum_of_digits words = Result.ok sum ∧
      sum.val = (digits (wordsNode words)).sum) ∧
    (∃ ds, wots.digits_from_words words = Result.ok ds ∧
      ds.val.map (·.val) = (digits (wordsNode words)).toList)

/-! ## The node that a one-time key signs -/

/-- The root of the levels of a tree, as `root` in `src/sign.rs` reads it: the first node of the
last level. -/
def rootOf (levels : alloc.vec.Vec (alloc.vec.Vec (Aeneas.Std.Array U8 20#usize))) :
    Option (Aeneas.Std.Array U8 20#usize) :=
  levels.val.getLast?.bind fun top => top.val.head?

/-- The Rust signer computes the node that each one-time key signs as the specification does,
for every signing key whose hashes are `Hashes::new` of its public seed, as `SigningKey::build`
makes them. `seedsOf signer` are the mode, the public seed and the two secret seeds of the key.
`signedNode` is the FORS public key at the position of a one-time key of layer 0, and the root of
the tree below the position of a one-time key of layers 1 and 2 (OTS1).

- Layer 0. `zpq_blake2_160.sign.fors_sign` is the Lean model of `sign::fors_sign` in
  `src/sign.rs`, which writes the FORS proofs of a signature and returns the node that the
  one-time key of layer 0 signs. For every digest whose FORS indices are below 1024, which
  `hash::message_digest` guarantees, every output buffer and every secret slot, it returns
  `signedNode` at the position `position 0 digest.index` of that key.
- Layers 1 and 2. `zpq_blake2_160.sign.tree` is the model of `sign::tree`, which builds the tree
  at the position `key` of layer 0 or 1; the signer passes its root to the one-time key of the
  layer above, at the position `position (key.layer + 1) key.tree`. For every clock whose laps
  return (`laps`: the untraced signer passes one that reads zero), every number of workers and
  every `key`, the root of the levels it returns is `signedNode` at that position.

In both cases the Rust function neither panics nor overflows nor diverges. The model of
`sign::tree` is the build without the `std` feature, which fills the leaves on one thread; the
signer calls it with one worker. -/
def SignedNodeRefines : Prop :=
  ∀ signer : sign.SigningKey,
    hash.Hashes.new signer.hashes.pk_seed = Result.ok signer.hashes →
    (∀ (digest : hash.MessageDigest) (out : Aeneas.Std.Array U8 3960#usize)
        (secret : Aeneas.Std.Array U8 20#usize),
      (∀ t < 18, digest.fors_leaves.val[t]!.val < 1024) →
      ∃ pk out' secret', sign.fors_sign signer digest out secret = Result.ok (pk, out', secret') ∧
        node pk = (signedNode Hashes.blake2 (seedsOf signer)
          (position 0 (u32 digest.index))).run) ∧
    (∀ (L : Type) (laps : trace.Laps L), (∀ s : L, ∃ r, laps.lap s = Result.ok r) →
      ∀ (key : hash.Position) (workers : Usize) (stopwatch : L) (h : key.layer.val < 2),
      ∃ levels trace stopwatch' root,
        sign.tree laps signer key workers stopwatch = Result.ok ((levels, trace), stopwatch') ∧
        rootOf levels = some root ∧
        node root = (signedNode Hashes.blake2 (seedsOf signer)
          (position ⟨key.layer.val + 1, by show _ < 3; omega⟩ (u32 key.tree))).run)

/-! ## The full signer -/

/-- What `SigningKey::build` establishes for a signing key (`KeyBuildRefines`), in the model
without the `std` feature: its hashes are `Hashes::new` of its public seed, its public key starts
with that seed, and its field `top` holds the levels that `sign::tree` returns for the top tree,
layer 2 and tree 0, with no clock. `sign::tree` does not read the field `top`. -/
def KeyBuilt (signer : sign.SigningKey) : Prop :=
  hash.Hashes.new signer.hashes.pk_seed = Result.ok signer.hashes ∧
  nodeAt (ofArray signer.public_key) 0 = node signer.hashes.pk_seed ∧
  ∃ workers timings,
    sign.tree trace.Untimed.Insts.Zpq_blake2_160TraceLaps
      { signer with top := alloc.vec.Vec.new _ }
      { layer := 2#usize, tree := 0#u32, leaf := 0#u32 } workers () =
      Result.ok ((signer.top, timings), ())

/-- The Rust signer computes the signature of the specification, for every built key and every
message (RB-SIGN step 3).

`zpq_blake2_160.sign.sign_honest` is the Lean model of `sign::sign_honest` in `src/sign.rs`, which
writes the signature that `SigningKey::sign` returns into a buffer of 7,812 bytes.
`Surface.Spec.Concrete.sign` is the signer of the specification with BLAKE2, for the secret key
`secretKeyOf signer`.

- If the specification returns the signature `σ`, the Rust function returns, and the bytes it
  wrote decode to `σ`.
- If the specification returns `none`, because the randomizer search or a one-time counter
  search is exhausted, the Rust function panics: the model is a failed assertion. -/
def SignRefines : Prop :=
  ∀ (signer : sign.SigningKey) (message : Aeneas.Std.Slice U8) (timings : trace.SignTrace)
    (out : Aeneas.Std.Array U8 7812#usize) (secret : Aeneas.Std.Array U8 20#usize),
    KeyBuilt signer →
    match Surface.Spec.Concrete.sign (secretKeyOf signer) (ofSlice message) with
    | some σ =>
      ∃ timings' out' secret',
        sign.sign_honest signer message timings out secret =
          Result.ok (timings', out', secret') ∧
        Signature.decode (ofArray out') = some σ
    | none => sign.sign_honest signer message timings out secret =
        Result.fail Error.assertionFailure

/-- The bytes that the Rust signer writes are the encoding of the signature of the specification,
for every built key and every message for which the specification returns a signature.

`SignRefines` compares the bytes through `Signature.decode`. This statement gives them: if
`Surface.Spec.Concrete.sign` returns the signature `σ`, then `zpq_blake2_160.sign.sign_honest`
returns, and the 7,812 bytes it wrote are `Signature.encode σ`, the fields of `σ` in the order of
spec section 7. -/
def SignEncodes : Prop :=
  ∀ (signer : sign.SigningKey) (message : Aeneas.Std.Slice U8) (timings : trace.SignTrace)
    (out : Aeneas.Std.Array U8 7812#usize) (secret : Aeneas.Std.Array U8 20#usize)
    (σ : Signature),
    KeyBuilt signer →
    Surface.Spec.Concrete.sign (secretKeyOf signer) (ofSlice message) = some σ →
    ∃ timings' out' secret',
      sign.sign_honest signer message timings out secret =
        Result.ok (timings', out', secret') ∧
      ofArray out' = σ.encode

/-! ## The key that `SigningKey::build` assembles -/

/-- The key that `SigningKey::build` assembles from the derived seeds is built, and it is the key
of the specification, for every mode, every pair of seeds, every public seed and every number of
workers.

`sign::key_gen` in `src/sign.rs`, which `SigningKey::build` calls, derives SK.seed and SK.prf
from the 40-byte secret (`derive_secrets`), and then calls two functions:
`zpq_blake2_160.sign.with_seeds` is the Lean model of `sign::with_seeds`, which makes a key with
the mode, the two seeds, the hashes of the public seed and no top tree, and
`zpq_blake2_160.sign.prepare_top` is the model of `sign::prepare_top`, which builds the top tree,
keeps its levels and writes its root to the public key. The clock is `Untimed`, as in
`SigningKey::from_seed`.

- Both functions return, without a panic, an overflow or divergence.
- The key that `prepare_top` returns satisfies `KeyBuilt`, the premise of `SignRefines`.
- If the seeds are those that `deriveSeeds` of the specification gives for a secret `K` and the
  mode, this key is the key of `Surface.Spec.Concrete.keyGen` for `K`, the public seed and the
  mode: the same seeds, and `PK.root` in the last 20 bytes of its public key.

The statement takes the seeds as given; `KeyGenRefines` adds that `derive_secrets` computes
`deriveSeeds`. The model of `prepare_top` is the build without the `std` feature, in which
`sign::tree` fills the leaves on one thread for every number of workers. -/
def KeyBuildRefines : Prop :=
  ∀ (mode : sign.KeyMode) (seed prf pk_seed : Aeneas.Std.Array U8 20#usize) (workers : Usize)
    (K : MasterKey),
    (deriveSeeds Hashes.blake2 K (modeOf mode)).run = (node seed, node prf) →
    ∃ key0 key timings,
      sign.with_seeds mode seed prf pk_seed = Result.ok key0 ∧
      sign.prepare_top trace.Untimed.Insts.Zpq_blake2_160TraceLaps key0 workers () =
        Result.ok (timings, key, ()) ∧
      KeyBuilt key ∧
      secretKeyOf key = Surface.Spec.Concrete.keyGen K (node pk_seed) (modeOf mode)

/-! ## Key generation from the 40-byte secret -/

/-- The key that `SigningKey::build` generates from a 40-byte secret is built, is the key of the
specification's `keyGen` and has its public key, for every secret, public seed, mode and number
of workers; and every secret slot that it is given holds zero bytes when it returns.

`zpq_blake2_160.sign.key_gen` is the Lean model of `sign::key_gen` in `src/sign.rs`, which
`SigningKey::build` calls with the secret it wipes on drop and with three zeroed slots that wipe
on drop. It derives SK.seed and SK.prf into the slots `seed` and `prf` through the slot `tag`
(`derive_secrets`), wipes `secret` and `tag`, makes the key (`with_seeds`), wipes `seed` and `prf`,
and builds the top tree (`prepare_top`). The clock is `Untimed`, as in `SigningKey::from_seed`.
`secretOf secret` is the 40-byte secret `K`.

- The function returns, without a panic, an overflow or divergence, for every content of the
  slots.
- The key satisfies `KeyBuilt`, the premise of `SignRefines` and `SignEncodes`.
- `secretKeyOf` of the key is `Surface.Spec.Concrete.keyGen` of `K`, the public seed and the
  mode: SK.seed and SK.prf of `deriveSeeds`, and `PK.root`.
- The 40 bytes of the key's public key, which `SigningKey::public_key` returns, are the encoding
  `S || PK.root` of the public key of that key.
- The secret and the three slots hold zero bytes: `primitive::wipe` writes zero bytes.

The model of `prepare_top` is the build without the `std` feature, which fills the leaves of the
top tree on one thread for every number of workers; `LeafChunksRefine` relates the threads of the
build with `std` to it. -/
def KeyGenRefines : Prop :=
  ∀ (mode : sign.KeyMode) (secret : Aeneas.Std.Array U8 40#usize)
    (pk_seed : Aeneas.Std.Array U8 20#usize) (workers : Usize)
    (tag : Aeneas.Std.Array U8 64#usize) (seed prf : Aeneas.Std.Array U8 20#usize),
    ∃ key timings,
      sign.key_gen trace.Untimed.Insts.Zpq_blake2_160TraceLaps mode secret pk_seed workers ()
          tag seed prf =
        Result.ok ((key, timings), Aeneas.Std.Array.repeat 40#usize 0#u8, (),
          Aeneas.Std.Array.repeat 64#usize 0#u8, Aeneas.Std.Array.repeat 20#usize 0#u8,
          Aeneas.Std.Array.repeat 20#usize 0#u8) ∧
      KeyBuilt key ∧
      secretKeyOf key = Surface.Spec.Concrete.keyGen (secretOf secret) (node pk_seed) (modeOf mode) ∧
      ofArray key.public_key =
        (Surface.Spec.Concrete.keyGen (secretOf secret) (node pk_seed) (modeOf mode)).publicKey.encode

/-- The Rust signer computes the signature of the specification, from the 40-byte secret to the
signature bytes: for every secret, public seed, mode, number of workers and message, and every
content of the slots and buffers.

`sign::key_gen` generates the key of `SigningKey::build` (`KeyGenRefines`), and
`sign::sign_honest` writes the signature that `SigningKey::sign` returns (`SignRefines`).

- If `Surface.Spec.Concrete.sign` returns the signature `σ` for the key of
  `Surface.Spec.Concrete.keyGen` and the message, the Rust function returns, and the 7,812 bytes
  it wrote are `Signature.encode σ`.
- If the specification returns `none`, because the randomizer search or a one-time counter
  search is exhausted, the Rust function panics: the model is a failed assertion. -/
def SignerRefines : Prop :=
  ∀ (mode : sign.KeyMode) (secret : Aeneas.Std.Array U8 40#usize)
    (pk_seed : Aeneas.Std.Array U8 20#usize) (workers : Usize)
    (tag : Aeneas.Std.Array U8 64#usize) (seed prf : Aeneas.Std.Array U8 20#usize)
    (message : Aeneas.Std.Slice U8) (timings : trace.SignTrace)
    (out : Aeneas.Std.Array U8 7812#usize) (slot : Aeneas.Std.Array U8 20#usize),
    ∃ key keyTimings rest,
      sign.key_gen trace.Untimed.Insts.Zpq_blake2_160TraceLaps mode secret pk_seed workers ()
          tag seed prf = Result.ok ((key, keyTimings), rest) ∧
      match Surface.Spec.Concrete.sign
          (Surface.Spec.Concrete.keyGen (secretOf secret) (node pk_seed) (modeOf mode))
          (ofSlice message) with
      | some σ =>
        ∃ timings' out' slot',
          sign.sign_honest key message timings out slot = Result.ok (timings', out', slot') ∧
          ofArray out' = σ.encode
      | none => sign.sign_honest key message timings out slot = Result.fail Error.assertionFailure

/-! ## The leaves of the top tree on several threads -/

/-- The chunks that `chunks_mut(size)` gives of a list: chunk `i` holds the elements from
`i * size` up to `(i + 1) * size` or the end of the list, for every `i` with `i * size` below the
length. -/
def chunksOf {α : Type} (size : Nat) (l : List α) : List (List α) :=
  (List.range ((l.length + size - 1) / size)).map fun i => (l.drop (i * size)).take size

/-- The chunks that the threads of a custody build fill hold, in order, the leaves that one call
of `fill_leaves` on all of them writes, for every chunk size, every key whose hashes are
`Hashes::new` of its public seed, every position with a layer below 3 and every content of the
leaves.

With the `std` feature and more than one worker, `SigningKey::leaves` in `src/sign.rs` splits the
leaves with `chunks_mut(size)` and runs, on its own thread for every chunk `i`,
`self.fill_leaves(key, i * size, chunk)`. Without `std`, and with one worker, it runs
`self.fill_leaves(key, 0, &mut leaves)`, whose model is the call of `sign.SigningKey.fill_leaves`
with `0#usize`; that model is the one of `KeyBuilt` and `KeyBuildRefines`.

- The call on all the leaves returns the slice `all`.
- The call on chunk `i` at offset `i * size` returns the leaves `outs[i]`, without a panic, an
  overflow or divergence.
- The chunks of `outs`, one per chunk of `chunksOf size`, together are `all`. -/
def LeafChunksRefine : Prop :=
  ∀ (signer : sign.SigningKey) (key : hash.Position)
    (leaves : Aeneas.Std.Slice (Aeneas.Std.Array U8 20#usize)) (size : Nat),
    hash.Hashes.new signer.hashes.pk_seed = Result.ok signer.hashes → key.layer.val < 3 →
    0 < size →
    ∃ (all : Aeneas.Std.Slice (Aeneas.Std.Array U8 20#usize))
      (outs : List (List (Aeneas.Std.Array U8 20#usize))),
      sign.SigningKey.fill_leaves signer key 0#usize leaves = Result.ok all ∧
      outs.length = (chunksOf size leaves.val).length ∧
      outs.flatten = all.val ∧
      ∀ i < outs.length, ∀ (start : Usize)
        (chunk : Aeneas.Std.Slice (Aeneas.Std.Array U8 20#usize)),
        start.val = i * size → chunk.val = (chunksOf size leaves.val)[i]! →
        ∃ out, sign.SigningKey.fill_leaves signer key start chunk = Result.ok out ∧
          out.val = outs[i]!

end Refinement
