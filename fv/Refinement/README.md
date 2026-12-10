# Refinement

The Aeneas refinement of the Rust verifier and of the Rust signer
(fv/plans/rust-refinement.md). It is a separate Lake package. `Extracted/` holds the Lean model that Aeneas generates from `src/`,
together with the hand-written definitions of the BLAKE2 boundary.
`Refinement/` holds the proofs.

## Layout

```
fv/Refinement/
  lakefile.toml        -- requires Mathlib, BonsaiFV (path ..) and the Aeneas Lean library
  lean-toolchain       -- leanprover/lean4:v4.36.0, as fv/
  lake-manifest.json   -- exact revisions; every package it shares with fv/lake-manifest.json is identical
  extract.sh           -- regenerates the generated files of Extracted/ from src/; --check compares them
  Extracted/
    Types.lean  Funs.lean        -- generated: the types and functions of the verifier and the signer
    TypesExternal_Template.lean  -- generated: the boundary types as axioms; not built
    FunsExternal_Template.lean   -- generated: the boundary functions as axioms; not built
    TypesExternal.lean           -- hand-written: the boundary types
    FunsExternal.lean            -- hand-written: the boundary functions, defined by Surface.Blake2 and the zero array
  Refinement/
    Bytes.lean                   -- conversions between Aeneas and Surface byte types, with lemmas
    Values.lean                  -- node, u32, positionOf, modeOf, seedsOf, secretKeyOf, secretOf: Rust values as values of Surface.Spec
    Statement.lean               -- the statement VerifyRefines, with no proof
    SignerStatement.lean         -- the statements CounterRefines, DigitSumRefines, SignedNodeRefines, SignRefines, SignEncodes, KeyBuildRefines, KeyGenRefines, SignerRefines, LeafChunksRefine
    Convert.lean                 -- relations of positions and hashes; lemmas about Surface.Spec
    Hash.lean                    -- src/hash.rs: reader, bits, addresses, F, H, T, fold_path, digest
    Wots.lean                    -- src/wots.rs: chains, digits, one-time public key
    Fors.lean                    -- src/fors.rs: FORS public key
    Verify.lean                  -- src/verify.rs: layer loop, verify_sized, and verify_refines
    Popcount.lean                -- the steps of wots::count_ones count the set bits (natural numbers only)
    Search.lean                  -- src/wots.rs, signer: digit sum, digits, counter search; counter_refines, digit_sum_refines
    SignWots.lean                -- src/sign.rs: secret_chain, wots_public_key
    Tree.lean                    -- src/sign.rs: leaves, merkle_levels, derived_sibling, tree
    SignFors.lean                -- src/sign.rs: fors_secret, fors_tree, fors_sign
    SignedNode.lean              -- signed_node_refines
    SignBytes.lean               -- src/sign.rs: the bytes that wots_sign writes
    Paths.lean                   -- the paths of subtree and prunedSubtree node by node; write_path
    Randomizer.lean              -- src/sign.rs: the randomizer search
    SignLayers.lean              -- src/sign.rs: the loop of sign_found over the three layers
    Sign.lean                    -- src/sign.rs: sign_found, sign_message, sign_honest; sign_refines
    Encode.lean                  -- a byte string that decodes to a signature is its encoding; sign_encodes
    KeyBuild.lean                -- src/sign.rs: with_seeds, prepare_top; key_build_refines
    LeafChunks.lean              -- src/sign.rs: fill_leaves on the chunks of the threads; leaf_chunks_refine
    KeyGen.lean                  -- src/sign.rs: derive_secrets, key_gen; key_gen_refines, signer_refines
    Audit.lean                   -- the release check of the ten theorems; no axiom in the package
```

Lake libraries:

- `Extracted`: `Types`, `Funs`, `TypesExternal` and `FunsExternal`.
- `Refinement`: everything under `Refinement/`.

The templates are checked in so that `extract.sh --check` also detects a change
of the boundary's signatures.

## Pinned versions

| Component | Pin |
| --- | --- |
| Aeneas | commit `0a8562fa5bf989a4ecfd7d89af51f6b70509142b`, release `nightly-2026.12.08-0a8562f` |
| Charon | commit `3f69bd9f4c823f77943875ae377a43b7e2c3117a` (version 0.1.338), the `charon-pin` of that Aeneas commit |
| Rust | `nightly-2026-11-25` with `rustc-dev`, `llvm-tools`, `rust-src` (the `rust-toolchain` of that Charon commit) |
| Lean | `leanprover/lean4:v4.36.0` (`backends/lean/lean-toolchain` of that Aeneas commit, and the toolchain of `fv/`) |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (tag `v4.36.0`) |

Aeneas publishes only nightly prereleases. Each `aeneas-linux-x86_64.tar.gz`
contains `aeneas`, the matching `charon` and `charon-driver`, the
`rust-toolchain` file, and `backends/lean`. No opam switch or Nix is needed.

## Dependencies

- `aeneas`: the `backends/lean` subdirectory of the Aeneas repository at the
  pinned commit. Lake downloads its prebuilt library,
  `lean-build-aeneas-x86_64-unknown-linux-gnu.tar.gz`, from the release.
- `BonsaiFV`: the formalization in `fv/`, by path. `FunsExternal.lean` imports
  `Surface.Blake2`, and the proofs import `Surface.Spec`. The signer proofs also
  import `Bonsai.SpecLemmas` and `Bonsai.Ots`, the lemmas about the
  specification's trees and signed nodes. Lake builds only the imported modules
  of `fv/`, into `fv/.lake/build`. A file of this package does not import a
  Mathlib module directly: Lake then warns that the file is not a module, and
  `--wfail` fails.
- `mathlib`: required directly with the URL and tag of `fv/lake-manifest.json`.
  The Aeneas library requires the same revision under the URL
  `…/mathlib4.git`. The direct requirement takes precedence, so Lake never
  rewrites the remote of the shared checkout.

`packagesDir` is `../.lake/packages`: the package uses `fv/`'s checkouts and
builds of Mathlib, VCVio and their dependencies, and adds `aeneas` beside them.
This works because every package in both manifests is at the same revision and
URL. An update of either manifest must keep them equal. The package stays
separate from `fv/` so that an Aeneas update, which may move its Lean and
Mathlib pins, does not move `fv/`'s, and so that the `fv/` build does not
depend on Aeneas.

## Setup

```sh
gh release download nightly-2026.12.08-0a8562f -R AeneasVerif/aeneas \
  -p aeneas-linux-x86_64.tar.gz
mkdir aeneas-bin && tar xzf aeneas-linux-x86_64.tar.gz -C aeneas-bin
rustup toolchain install nightly-2026-11-25 --profile minimal \
  -c rustc-dev,llvm-tools,rust-src
export AENEAS_BIN="$PWD/aeneas-bin"
```

## Regenerating `Extracted/`

```sh
fv/Refinement/extract.sh          # rewrites the four generated files
fv/Refinement/extract.sh --check  # fails if they differ from fresh output
```

The script checks the versions of `aeneas` and `charon` in `$AENEAS_BIN` and the
Rust toolchain, then runs, from the crate root:

```sh
charon cargo --preset=aeneas \
  --start-from 'zpq_blake2_160::verify::verify' \
  --start-from 'zpq_blake2_160::sign::sign_honest' \
  --start-from 'zpq_blake2_160::sign::key_gen' \
  --opaque 'zpq_blake2_160::primitive' \
  --opaque 'zpq_blake2_160::sign::{core::ops::drop::Drop<zpq_blake2_160::sign::SigningKey>}' \
  --dest-file bonsai.llbc -- --no-default-features --features sign --lib
aeneas -backend lean -split-files -use-lean-modules false -subdir Extracted \
  -no-progress-bar -abort-on-error -dest <tmp> bonsai.llbc
```

- `--start-from` limits the translation to the call graphs of three roots: the
  verifier; `sign::sign_honest`, which writes the signature that
  `SigningKey::sign` returns; and `sign::key_gen`, which generates the key of
  `SigningKey::build` from the 40-byte secret. The call graph of `sign_honest`
  holds the randomizer search, `sign_found` with the FORS signature and the
  three layers, the counter search, `wots_sign`, `tree` and `write_path`; that
  of `key_gen` holds `derive_secrets`, `with_seeds` and `prepare_top`. Charon
  takes free functions as roots, not methods of an `impl`, which is why these
  functions, `sign_message`, `sign_found`, `fors_sign`, `wots_sign` and `tree`
  are free functions of `src/sign.rs`. `SigningKey::sign` runs `sign_honest`
  on a wiped heap buffer and a wiped slot for secrets (`sign_buffered`), and
  `SigningKey::build` runs `key_gen` on its input, which `SecretInput` wipes on
  drop, and on three `Zeroizing` slots; these shells stay outside the
  extraction.
- One run translates the verifier and the signer, so the functions they share
  (`hash.rs`, `fors::compress_roots`, `wots::compress_endpoints`) have one Lean
  model, and the lemmas of the verifier proof apply to the signer.
- `--no-default-features --features sign` leaves out `std` and `trace`. The
  verifier's functions do not depend on the `sign` feature: every declaration of
  the verifier's model is the same text as in an extraction without it, up to
  its `Source:` line. Without `std`, `SigningKey::leaves` has no threaded
  branch.
- `--opaque` keeps the boundary module (below) without bodies, and the `Drop`
  impl of `SigningKey`. `key_gen` holds a key across calls that may unwind, so
  Charon reaches that impl, whose calls of `zeroize` would be axioms of the
  template. The model has no drops, no extracted function calls the impl, and
  `FunsExternal.lean` does not define it.
- Charon builds the `dev` profile into `target/charon`. The MIR therefore has
  overflow checks, which matches Aeneas's checked arithmetic, and
  `debug_assert!(signature.0.is_empty())` in `verify_sized` becomes a `massert`
  that the proof discharges.
- `-use-lean-modules false` writes plain Lean files, which can import the plain
  files of `fv/`.
- `-split-files` writes `Types.lean`, `Funs.lean`, `TypesExternal_Template.lean`
  and `FunsExternal_Template.lean`. The script prepends a header that names
  the commands and the tool versions. The output is deterministic, and the
  `Source:` line numbers in it follow `src/`, so any change to the verifier's
  source changes the output.

`charon` warns that `cargo-miri` is missing and falls back to rustc's default
sysroot. Aeneas warns that its `core::iter::range::Step` model has no
`forward_overflowing` or `backward_overflowing`. Neither affects the output,
which type-checks.

## Building

```sh
cd fv/Refinement && lake build --wfail
```

The build has no warnings. `#print axioms zpq_blake2_160.verify.verify` and
`#print axioms` of the ten theorems below list `propext`, `Classical.choice`
and `Quot.sound`. The package contains no `axiom`, no `sorry`, no
`native_decide` and no `bv_decide`. `Popcount.lean` decides one claim on the
256 values of a byte with `decide +kernel`, which is kernel reduction and adds
no axiom. The `Refinement` library builds in about one minute.

The generated functions are executable. `(zpq_blake2_160.verify.verify pk m
sig).match` evaluates to `.ok true` on the signatures in `vectors/` and to
`.ok false` on altered ones, in about three seconds per call in the
interpreter.

`Refinement/Audit.lean` gates the build, in the style of `#release` in
`fv/Audit.lean`. `#refinement_release thm : Statement` fails unless `Statement`
is a definition of `Refinement.Statement` or `Refinement.SignerStatement` of
type `Prop`, `thm` is a theorem whose type is that constant, with no hypotheses
or universe parameters, its axioms are among `propext`, `Classical.choice` and
`Quot.sound`, and no module of `Extracted` or `Refinement` declares an `axiom`.
On success it logs one info line that lists the axioms and the modules checked.
It registers `verify_refines`, `counter_refines`, `digit_sum_refines`,
`signed_node_refines`, `sign_refines`, `sign_encodes`, `key_build_refines`,
`leaf_chunks_refine`, `key_gen_refines` and `signer_refines`.

The CI job `refinement` of `.github/workflows/fv.yml` runs `extract.sh --check`
with the pinned release bundle and then `lake build --wfail` in this directory.

## The refinement theorem

`Refinement/Statement.lean` states, and `Refinement/Verify.lean` proves:

```lean
def VerifyRefines : Prop :=
  ∀ pk m sig : Slice U8,
    zpq_blake2_160.verify.verify pk m sig =
      Result.ok (Surface.Spec.Concrete.verify (ofSlice pk) (ofSlice m) (ofSlice sig))

theorem verify_refines : VerifyRefines
```

The Rust verifier returns the specification's verdict on every public key,
message and signature, and never panics, overflows or diverges. The
`debug_assert!(signature.0.is_empty())` of `verify_sized` is the `massert` of
the extracted loop; `verify_sized_loop_spec` proves that it holds.

The review surface of the theorem is `Statement.lean`, the definitions of
`Bytes.lean`, and the boundary definitions `Extracted/TypesExternal.lean` and
`Extracted/FunsExternal.lean`. The definitions of `Convert.lean` and
`Verify.lean` (`PosRel`, `HashesRel`, `pkOf`, `digitDigest`, `layerOffset`,
`layersFrom`) appear only in lemmas.

The proof has one lemma per extracted function and per loop. Each states that
the function returns `ok` of the corresponding function of `Surface.Spec` on
the converted arguments, in the form `f args ⦃ r => … ⦄` of the Aeneas library.
The proofs use the Aeneas tactics `step` and `scalar_tac`, core tactics such as
`simp`, `omega` and `decide`, and `loop.spec_decr_nat` with an invariant for each
loop. They do not use `bv_tac`, which closes goals with `bv_decide` and so adds
an axiom (`<decl>._native.bv_decide.ax_…` in Lean v4.36): the bit operations of
`bits`, `Position::new` and `to_be_bytes` are proven on natural numbers.

| Rust | Lemma | Specification |
| --- | --- | --- |
| `Reader::take`, `Reader::node`, `truncate` | `Reader.take_spec`, `Reader.node_spec`, `truncate_spec` | `List.take`, `List.drop`; `nodeAt` through `node_eq_nodeAt` |
| `bits` | `bits_loop_spec`, `bits_spec` | `bits` |
| `HEIGHTS[layer]`, `Position::new` | `heights_index_spec`, `Position.new_spec` | `height`, `position` |
| `Position::address`, `tree_node`, `fors_node` | `Position.address_spec`, `Position.tree_node_spec`, `Position.fors_node_spec` | `Address.encode` of `Position.address`, `treeNode`, `forsNode` |
| `Hashes::new`, `f`, `h`, `t` | `Hashes.new_spec`, `Hashes.f_spec`, `Hashes.h_spec`, `Hashes.t_spec` | `Hashes.blake2.F`, `H`, `T` |
| `fold_path` | `fold_path_loop_spec`, `fold_path_spec` | `rootFromPath` |
| `inner_hash`, `message_hash`, `message_digest` | `inner_hash_spec`, `message_hash_spec`, `message_digest_closure_spec`, `message_digest_spec` | `Hashes.I`, `messageDigest`, `forsIndices`, `positionJ` |
| `wots::chain` | `chain_loop_spec` | `chain` |
| `wots::digit_hash`, `digits` | `digit_hash_spec`, `digits_closure_spec`, `digits_spec` | `digitHash`, `isLeadingBitZero`, `digit` |
| `wots::digit_sum` | `digit_sum_loop_spec`, `digit_sum_spec` | the sum of `digits` |
| `wots::compress_endpoints`, `public_key_from_digits` | `compress_endpoints_spec`, `public_key_from_digits_loop_spec`, `public_key_from_digits_spec` | `otsPublicKey` of the 53 chain ends |
| `wots::public_key_from_signature` | `public_key_from_signature_spec` | `otsPublicKeyFromSig` |
| `fors::first_leaf`, `compress_roots`, `public_key_from_signature` | `first_leaf_spec`, `fors_closure_spec`, `compress_roots_spec`, `fors_loop_spec`, `fors_public_key_from_signature_spec` | `forsRootFromProof`, `forsPublicKeyFromSig` |
| the layer loop of `verify_sized` | `tree_closure_spec`, `layer_body_spec`, `array_eq_spec`, `verify_sized_loop_spec` | `xmssRootFromSig`; the three layers of `verifySignature` |
| `verify_sized`, `verify` | `verify_sized_spec`, `verify_refines` | `Surface.Spec.Concrete.verify` |

The Rust code reads the signature through a `Reader` at running offsets, and the
specification decodes it into a `Signature` first. Each lemma about a function
that takes a reader states its result with `nodeAt` and `be32At` at offsets
relative to the reader, and the bytes that it consumes. `nodeAt_drop`,
`nodeAt_take`, `be32At_drop` and `be32_be32At` move these reads to the offsets of
`Signature.decode`.

## The signer theorems

`Refinement/SignerStatement.lean` states three properties of the signer, the
signer invariants of RB-SIGN (fv/plans/rust-refinement.md). `node`, `u32`,
`positionOf` and `seedsOf` of `Refinement/Values.lean` read a Rust node, word,
position and signing key as values of the specification.

```lean
def CounterRefines : Prop :=
  ∀ (seed : Array U8 20#usize) (key : hash.Position) (message : Array U8 20#usize)
    (h : key.layer.val < 3),
    match (otsCounter Hashes.blake2 (node seed) (positionOf key h) (node message)).run with
    | some (c, ds) =>
      ∃ counter digits, wots.smallest_counter seed key message = Result.ok (counter, digits) ∧
        u32 counter = c ∧ digits.val.map (·.val) = ds.toList
    | none => wots.smallest_counter seed key message = Result.fail Error.assertionFailure

def DigitSumRefines : Prop :=
  ∀ words : Array U32 5#usize,
    (∃ sum, wots.sum_of_digits words = Result.ok sum ∧
      sum.val = (digits (wordsNode words)).sum) ∧
    (∃ ds, wots.digits_from_words words = Result.ok ds ∧
      ds.val.map (·.val) = (digits (wordsNode words)).toList)

def SignedNodeRefines : Prop :=
  ∀ signer : sign.SigningKey,
    hash.Hashes.new signer.hashes.pk_seed = Result.ok signer.hashes →
    (∀ (digest : hash.MessageDigest) (out : Array U8 3960#usize) (secret : Array U8 20#usize),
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
```

- `counter_refines : CounterRefines` (OTS2, `Search.lean`). `wots::smallest_counter`,
  which the signer calls for every layer, returns the smallest qualifying
  counter of the specification with its digits. When the specification's search
  is exhausted, the Rust function panics: the model fails with the assertion
  `counter < u32::MAX`, "one-time counter exhausted".
- `digit_sum_refines : DigitSumRefines` (`Search.lean`). The digit sum from the
  three masks and `wots::count_ones`, and the digits from the words, are those
  of the 20 bytes `wordsNode words` that the five words hold, for every value
  of the words.
- `signed_node_refines : SignedNodeRefines` (OTS1, `SignedNode.lean`). The node
  that the signer hands to the one-time key of each layer is `signedNode`: at
  layer 0 the FORS public key that `sign::fors_sign` returns, and at layers 1
  and 2 the root of the tree that `sign::tree` builds in the layer below.
  `rootOf` reads the root as `root` in `src/sign.rs` does, the first node of the
  last level. The premise on the hashes holds for every key that
  `SigningKey::build` makes, and the premise on the FORS indices for every
  digest that `hash::message_digest` returns. `sign::tree` is generic in the
  clock `trace::Laps`; the statement covers every clock whose laps return, and
  the untraced signer passes `trace::Untimed`, whose laps read zero.

| Rust | Lemma | Specification |
| --- | --- | --- |
| `wots::count_ones` | `Popcount.swar_eq`, `count_ones_spec` | the number of set bits, `Popcount.pop 32` |
| `DIGIT_BIT_MASKS`, `wots::sum_of_digits` | `masks_index_spec`, `maskedSum_sum`, `sum_of_digits_loop_spec`, `sum_of_digits_spec` | the sum of the 53 digits read from the words |
| `wots::word_bit`, `digits_from_words` | `word_bit_spec`, `digits_from_words_closure_spec`, `digits_from_words_spec` | `digit` |
| `Prefixed::new`, `Prefixed::finish`, `DigitSearch::new`, `try_counter` | `Prefixed.new_spec`, `Prefixed.finish_spec`, `DigitSearch.new_spec`, `try_counter_closure_spec`, `DigitSearch.try_counter_spec` | the 32-byte digest of the digit hash as five big-endian words (`WordsOf`); `isLeadingBitZero`, the digit sum |
| `wots::first_counter`, `smallest_counter` | `first_counter_body_spec`, `first_counter_loop_spec`, `first_counter_spec`, `smallest_counter_closure_spec`, `counter_refines` | `searchFrom`, `otsAttempt`, `otsCounter` |
| `SigningKey::secret_chain`, `wots_public_key` | `secret_chain_loop_spec`, `secret_chain_spec`, `wots_public_key_loop_spec`, `wots_public_key_spec` | `otsChainValue`, `otsLeaf` |
| `SigningKey::fill_leaves`, `leaves` | `fill_leaves_loop_spec`, `leaves_spec` | `xmssLeaf` for the built leaves |
| `sign::merkle_levels` | `merkle_parents_loop_spec`, `merkle_levels_loop_spec`, `merkle_levels_spec` | `Roadmap.L3.node` at every level (`LevelsOk`) |
| `SigningKey::derived_sibling` | `derived_sibling_spec` | `derivedSibling` |
| `sign::tree` | `live_heights_index_spec`, `sign_tree_closure_spec`, `tree_loop_spec`, `tree_spec` | `Bonsai.L3P.spine` (`treeSpine`), `xmssRoot` |
| `SigningKey::fors_secret`, `fors_tree` | `fors_secret_spec`, `fors_tree_carry_spec`, `fors_tree_loop_spec`, `fors_tree_spec` | `forsSecret`; the root of `forsTree` (`forsNodeOf`) |
| `sign::fors_sign` | `fors_path_loop_spec`, `fors_sign_loop_spec`, `fors_sign_spec` | the first component of `forsSign` |

The search loop of `first_counter` is proven by induction on the counters left
with the equation of `loop`, because its postcondition includes the failing
case.

The streamed FORS tree of `fors_tree` is a binary counter. After `n` leaves the
waiting node at height `h` is the left node of index `first / 2^h + n / 2^h - 1`
for every set bit `h` of `n` (`Waiting`). The inner loop of leaf `l` carries a
node up through the low one bits of `l` and stops at the lowest zero bit, or at
height 10 after leaf 1023, where the node is the root (`carry_stop`,
`carry_step`, `carry_root`).

## The full signer

`Refinement/SignerStatement.lean` states, and `Refinement/Sign.lean` proves,
that the Rust signer computes the signature of the specification (RB-SIGN
step 3):

```lean
def KeyBuilt (signer : sign.SigningKey) : Prop :=
  hash.Hashes.new signer.hashes.pk_seed = Result.ok signer.hashes ∧
  nodeAt (ofArray signer.public_key) 0 = node signer.hashes.pk_seed ∧
  ∃ workers timings,
    sign.tree trace.Untimed.Insts.Zpq_blake2_160TraceLaps
      { signer with top := alloc.vec.Vec.new _ }
      { layer := 2#usize, tree := 0#u32, leaf := 0#u32 } workers () =
      Result.ok ((signer.top, timings), ())

def SignRefines : Prop :=
  ∀ (signer : sign.SigningKey) (message : Slice U8) (timings : trace.SignTrace)
    (out : Array U8 7812#usize) (secret : Array U8 20#usize),
    KeyBuilt signer →
    match Surface.Spec.Concrete.sign (secretKeyOf signer) (ofSlice message) with
    | some σ =>
      ∃ timings' out' secret',
        sign.sign_honest signer message timings out secret =
          Result.ok (timings', out', secret') ∧
        Signature.decode (ofArray out') = some σ
    | none => sign.sign_honest signer message timings out secret =
        Result.fail Error.assertionFailure

theorem sign_refines : SignRefines
```

`sign::sign_honest` writes the signature that `SigningKey::sign` returns. For
every key that satisfies `KeyBuilt`, every message and every content of the
buffers it is given, it returns bytes that decode to the signature of
`Surface.Spec.Concrete.sign` for the key `secretKeyOf signer`, and it fails an
assertion when the specification returns `none`: the model is the panic of an
exhausted randomizer search or one-time counter search. It never overflows or
diverges, and it fails in no other way.

`Refinement/Encode.lean` proves that the bytes are the encoding of that
signature:

```lean
def SignEncodes : Prop :=
  ∀ (signer : sign.SigningKey) (message : Slice U8) (timings : trace.SignTrace)
    (out : Array U8 7812#usize) (secret : Array U8 20#usize) (σ : Signature),
    KeyBuilt signer →
    Surface.Spec.Concrete.sign (secretKeyOf signer) (ofSlice message) = some σ →
    ∃ timings' out' secret',
      sign.sign_honest signer message timings out secret =
        Result.ok (timings', out', secret') ∧
      ofArray out' = σ.encode

theorem sign_encodes : SignEncodes
```

It follows from `sign_refines` and `encode_of_decode`: a byte string that
decodes to a signature is the encoding of that signature, because the fields
that `Signature.decode` reads cover the 7,812 bytes.

`KeyBuilt` is what `SigningKey::build` establishes: the hashes are
`Hashes::new` of the public seed, the public key starts with that seed, and
the field `top` holds the levels of `sign::tree` for the top tree.
`Refinement/KeyBuild.lean` proves it for the two functions with which
`sign::key_gen`, the key generation of `build`, assembles the key from the
derived seeds:

```lean
def KeyBuildRefines : Prop :=
  ∀ (mode : sign.KeyMode) (seed prf pk_seed : Array U8 20#usize) (workers : Usize)
    (K : MasterKey),
    (deriveSeeds Hashes.blake2 K (modeOf mode)).run = (node seed, node prf) →
    ∃ key0 key timings,
      sign.with_seeds mode seed prf pk_seed = Result.ok key0 ∧
      sign.prepare_top trace.Untimed.Insts.Zpq_blake2_160TraceLaps key0 workers () =
        Result.ok (timings, key, ()) ∧
      KeyBuilt key ∧
      secretKeyOf key = Surface.Spec.Concrete.keyGen K (node pk_seed) (modeOf mode)

theorem key_build_refines : KeyBuildRefines
```

`sign::with_seeds` makes a key with the mode, SK.seed, SK.prf, the hashes of
the public seed and no top tree. `sign::prepare_top` builds the top tree,
keeps its levels and writes its root to the public key. Both return for every
input. The key that `prepare_top` returns satisfies `KeyBuilt`, and when the
two seeds are those of the specification's `deriveSeeds` for a secret `K`, it
is the key of `Surface.Spec.Concrete.keyGen`: the same seeds, and `PK.root` in
the last 20 bytes of the public key.

| Rust | Lemma | Specification |
| --- | --- | --- |
| `SigningKey::randomizer_prefix`, `randomizer` | `randomizer_prefix_spec`, `randomizer_body_spec`, `randomizer_loop_spec`, `randomizer_spec` | `randomizerCandidate`, `findRandomizer`; a failed assertion when it returns `none` |
| `SigningKey::fors_tree` | `fors_tree_carry_spec`, `fors_tree_loop_spec`, `fors_tree_spec` (`PathAt`) | the root and the siblings of the opened leaf |
| `sign::fors_sign` | `fors_path_loop_spec`, `fors_sign_loop_spec`, `fors_sign_spec` (`ForsProofAt`) | the FORS public key; for each tree the secret of the opened leaf and its ten siblings, at their offsets |
| `sign::wots_sign` | `wots_sign_loop_spec`, `wots_sign_spec` | `be32` of the counter and `otsChainValue` of every chain at its digit |
| `sign::tree` | `tree_loop_spec`, `tree_spec` (`LowerLevels`) | every level: the nodes over the built leaves, then the leftmost node with the derived sibling |
| `sign::write_path`, `root` | `write_path_loop_spec`, `write_path_spec`, `root_spec` | the path of `prunedSubtree` for a built leaf (`subtree_snd`, `prunedSubtree_snd`, `pathNode`, `xmssTree_path`), and the root |
| `Honest::counter` | `honest_counter_spec`, `honest_counter_fail` | `otsCounter`; a failed assertion when it returns `none` |
| one iteration of the loop of `sign_found` | `sign_found_body_spec`, `sign_found_body_fail`, `sign_found_body_done`, `sign_found_layer` | `XmssSig.read` of the layer of `xmssSign` at the offset of the layer, and its root; a failed assertion when `xmssSign` returns `none` |
| the loop of `sign_found` | `sign_found_loop_unfold`, `sign_found_loop_spec` | the three layers of `signDetail` (`signLayers`) |
| `sign::sign_found` | `sign_found_spec` (`ReturnsOrAsserts`) | `Signature.decode` of the buffer: the randomizer, the proofs of `forsSign` (`forsTree_path`) and the three layers |
| `sign::sign_message`, `sign_honest` | `sign_run`, `sign_refines`; `encode_of_decode`, `sign_encodes` | `Surface.Spec.Concrete.sign`; `Signature.encode` of its signature |
| `sign::boxed`, `with_seeds` | `boxed_spec`, `with_seeds_spec` | the seeds, `Hashes::new` of the public seed |
| `sign::prepare_top` | `prepare_top_spec`, `levels_unique`, `key_build_refines` | `xmssRoot` of tree 0 of layer 2 as `PK.root`; `Surface.Spec.Concrete.keyGen` (`keyGen_run`) |
| `KEY_LABEL`, `PUBLISHED_PARAMETER_BLOCK`, the mode byte | `key_label`, `published_parameter_block`, `mode_byte` | `keyLabel`, `parameterBlock`, `Mode.byte` |
| `sign::derive_secret`, `derive_secrets` | `derive_secret_spec`, `derive_secrets_spec` | `Hashes.seed`; `deriveSeeds` |
| `sign::key_gen` | `nodeAt_split`, `key_gen_refines` | `Surface.Spec.Concrete.keyGen` and the encoding of its public key |
| `sign::key_gen`, then `sign::sign_honest` | `signer_refines` | `Signature.encode` of `Surface.Spec.Concrete.sign` for the key of `keyGen` |
| `SigningKey::fill_leaves` on chunks | `fill_leaves_spec`, `flatten_chunksOf`, `getElem!_chunksOf`, `leaf_chunks_refine` | the leaves of one call on all of them |

The loop of `sign_found` is unfolded three times with the equation of `loop`,
because its statement includes the failing case. Each iteration keeps the
bytes before its offset, so a field written by an earlier step is read
unchanged in the final buffer (`nodeAt_of_take_eq`, `xmssSig_read_of_take_eq`).
`ReturnsOrAsserts m Q` says that the model `m` returns `v` with `Q (some v)` or
fails an assertion with `Q none`; `returnsOrAsserts_bind` passes a step that
returns, so one proof of `sign_found` covers both outcomes.

`KeyBuilt` names a run of `sign::tree` on the finished key without its levels,
and `prepare_top` runs `sign::tree` before it writes the root to the public
key. Both runs return the same levels, because the levels of a tree are
determined by its nodes (`levels_unique`).

`SigningKey::build` calls `sign::key_gen`, which derives the seeds from the
40-byte secret, wipes the secret and the tag, makes the key with `with_seeds`,
wipes the seeds and builds the top tree with `prepare_top`.
`Refinement/KeyGen.lean` proves:

```lean
def KeyGenRefines : Prop :=
  ∀ (mode : sign.KeyMode) (secret : Array U8 40#usize) (pk_seed : Array U8 20#usize)
    (workers : Usize) (tag : Array U8 64#usize) (seed prf : Array U8 20#usize),
    ∃ key timings,
      sign.key_gen trace.Untimed.Insts.Zpq_blake2_160TraceLaps mode secret pk_seed workers ()
          tag seed prf =
        Result.ok ((key, timings), Array.repeat 40#usize 0#u8, (),
          Array.repeat 64#usize 0#u8, Array.repeat 20#usize 0#u8,
          Array.repeat 20#usize 0#u8) ∧
      KeyBuilt key ∧
      secretKeyOf key = Surface.Spec.Concrete.keyGen (secretOf secret) (node pk_seed) (modeOf mode) ∧
      ofArray key.public_key =
        (Surface.Spec.Concrete.keyGen (secretOf secret) (node pk_seed) (modeOf mode)).publicKey.encode

theorem key_gen_refines : KeyGenRefines

def SignerRefines : Prop :=
  ∀ (mode : sign.KeyMode) (secret : Array U8 40#usize) (pk_seed : Array U8 20#usize)
    (workers : Usize) (tag : Array U8 64#usize) (seed prf : Array U8 20#usize)
    (message : Slice U8) (timings : trace.SignTrace)
    (out : Array U8 7812#usize) (slot : Array U8 20#usize),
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

theorem signer_refines : SignerRefines
```

For every mode, secret, public seed, number of workers and content of the
slots, `key_gen` returns a key that satisfies `KeyBuilt`, is the key of
`Surface.Spec.Concrete.keyGen` and holds the encoding `S || PK.root` of its
public key, which `SigningKey::public_key` returns; the secret and the three
slots it returns are zero bytes, the definition of `primitive::wipe`. With
`sign_honest` on that key, the Rust signer writes the encoding of the
specification's signature for every message, and panics exactly when the
specification returns `none`. `secretOf` reads a Rust `[u8; 40]` as the
secret `K`, a `MasterKey`. The derivation hashes `PUBLISHED_PARAMETER_BLOCK`, whose bytes are
those of `parameterBlock`; a constant assertion of `src/params.rs` compares it
with the built `PARAMETER_BLOCK`.

With the `std` feature and more than one worker, `SigningKey::leaves` fills the
leaves on several threads. `Refinement/LeafChunks.lean` proves the statement
about the extracted `fill_leaves` that the threads need:

```lean
def chunksOf {α : Type} (size : Nat) (l : List α) : List (List α) :=
  (List.range ((l.length + size - 1) / size)).map fun i => (l.drop (i * size)).take size

def LeafChunksRefine : Prop :=
  ∀ (signer : sign.SigningKey) (key : hash.Position)
    (leaves : Slice (Array U8 20#usize)) (size : Nat),
    hash.Hashes.new signer.hashes.pk_seed = Result.ok signer.hashes → key.layer.val < 3 →
    0 < size →
    ∃ (all : Slice (Array U8 20#usize)) (outs : List (List (Array U8 20#usize))),
      sign.SigningKey.fill_leaves signer key 0#usize leaves = Result.ok all ∧
      outs.length = (chunksOf size leaves.val).length ∧
      outs.flatten = all.val ∧
      ∀ i < outs.length, ∀ (start : Usize) (chunk : Slice (Array U8 20#usize)),
        start.val = i * size → chunk.val = (chunksOf size leaves.val)[i]! →
        ∃ out, sign.SigningKey.fill_leaves signer key start chunk = Result.ok out ∧
          out.val = outs[i]!

theorem leaf_chunks_refine : LeafChunksRefine
```

`chunksOf size` is the split of `chunks_mut(size)`. For every chunk size, the
call on chunk `i` at offset `i * size` returns the leaves `outs[i]`, and these
chunks together are the leaves that the call on all of them at offset 0
returns, which is the model's one-thread loop.

Three facts about the shells around the extracted functions are read from
`src/sign.rs` and are not theorems:

- `SigningKey::build` calls `key_gen` with its mode, its input, its public
  seed, the number of workers and the clock that its two closures return, and
  three zeroed `Zeroizing` slots, and returns the result. `SecretInput` and the
  slots wipe the input and the slots again when `build` returns or unwinds.
  `SigningKey::from_seed` passes `default_workers` and `Untimed`.
- `SigningKey::sign` passes the key, the message and a zeroed buffer and slot
  to `sign_honest` and returns the buffer (`sign_buffered`).
- With the `std` feature and more than one worker, `SigningKey::leaves` runs
  `fill_leaves(key, i * chunk_size, chunk)` on a thread of
  `std::thread::scope` for every chunk `i` of `chunks_mut(chunk_size)`, and the
  scope returns once every thread has. `chunk_size` is positive because the
  number of leaves is a power of two.

## The BLAKE2 boundary

`src/primitive.rs` holds every call into the `blake2` crate on the verifier's
path, those of the signer's counter search, derived siblings, randomizer
search and seed derivation, and the wipe of a secret:

```rust
pub(crate) struct Seeded { short: Blake2sCore<U32>, long: Blake2bCore<U64> }
impl Seeded {
    pub(crate) fn new(pk_seed: &[u8; N]) -> Self;
    // BLAKE2s-256 of the seed block, address, nodes.
    pub(crate) fn short<const K: usize>(&self, address: &[u8; 22], nodes: &[[u8; N]; K]) -> [u8; 32];
    // BLAKE2b-512 of the seed block, address, nodes.
    pub(crate) fn long(&self, address: &[u8; 22], nodes: &[[u8; N]]) -> [u8; 64];
}
pub(crate) fn blake2b_512(parts: &[&[u8]]) -> [u8; 64];
pub(crate) fn blake2s_256(parts: &[&[u8]]) -> [u8; 32];

// With the sign feature:
pub(crate) struct Prefixed(Blake2s256);
impl Prefixed {
    pub(crate) fn new(parts: &[&[u8]]) -> Self;
    // BLAKE2s-256 of the prefix followed by the suffix.
    pub(crate) fn finish(&self, suffix: &[u8]) -> [u8; 32];
}
// BLAKE2b-512 with a 20-byte key, of the seed followed by the parts.
pub(crate) fn keyed_blake2b_512(key: &[u8; N], seed: &[u8; N], parts: &[&[u8]]) -> [u8; 64];
pub(crate) struct KeyedPrefix(KeyedBlake2b);
impl KeyedPrefix {
    pub(crate) fn new(key: &[u8; N], seed: &[u8; N], parts: &[&[u8]]) -> Self;
    // BLAKE2b-512 with the key, of the seed, the prefix and the suffix.
    pub(crate) fn finish(&self, suffix: &[u8]) -> [u8; 64];
}
// BLAKE2b-512 with the 40-byte key, of the label followed by the parts, into `tag`.
pub(crate) fn keyed_blake2b_512_into(key: &[u8; 2 * N], label: &[u8], parts: &[&[u8]], tag: &mut [u8; 64]);
// Zero bytes in place of `secret`, through zeroize.
pub(crate) fn wipe<const L: usize>(secret: &mut [u8; L]);
```

`Hashes` holds `pk_seed` and a `Seeded`. F calls `short(&address, &[*value])`,
H calls `short(&address, &[*left, *right])`, T calls `long`, the two
message-digest stages call `blake2b_512`, and the digit hash calls
`blake2s_256`. `short` is always inlined, so F and H hash inputs of a length
fixed at compile time. The counter search keeps the digit-hash input before the
counter in a `Prefixed` (`wots::DigitSearch`) and calls `finish` for every
counter, so the compression of the prefix runs once per search. A derived
sibling is `keyed_blake2b_512`, which runs the keyed state of `src/backend.rs`.
The randomizer search keeps that keyed state after the public seed, the message
label and the message in a `KeyedPrefix` and calls `finish` for every counter.
The parameter hash of key generation is `blake2b_512` of
`PUBLISHED_PARAMETER_BLOCK`. Each seed derivation is `keyed_blake2b_512_into`
under the 40-byte secret, of the key label followed by the mode and role bytes
and the parameter hash, which runs the keyed state of `src/backend.rs` and
writes the tag into a slot of the caller. `key_gen` wipes the secret and its
slots with `wipe`.

`TypesExternal.lean` and `FunsExternal.lean` (namespace `zpq_blake2_160`)
define:

```lean
def primitive.Seeded : Type := Aeneas.Std.Array U8 20#usize
def primitive.Seeded.new (pk_seed : Array U8 20#usize) : Result primitive.Seeded
def primitive.Seeded.short {K : Usize} (self : primitive.Seeded) (address : Array U8 22#usize)
    (nodes : Array (Array U8 20#usize) K) : Result (Array U8 32#usize)
def primitive.Seeded.long (self : primitive.Seeded) (address : Array U8 22#usize)
    (nodes : Slice (Array U8 20#usize)) : Result (Array U8 64#usize)
def primitive.blake2b_512 (parts : Slice (Slice U8)) : Result (Array U8 64#usize)
def primitive.blake2s_256 (parts : Slice (Slice U8)) : Result (Array U8 32#usize)
def primitive.Prefixed : Type := List U8
def primitive.Prefixed.new (parts : Slice (Slice U8)) : Result primitive.Prefixed
def primitive.Prefixed.finish (self : primitive.Prefixed) (suffix : Slice U8) :
    Result (Array U8 32#usize)
def primitive.keyed_blake2b_512 (key seed : Array U8 20#usize) (parts : Slice (Slice U8)) :
    Result (Array U8 64#usize)
def primitive.KeyedPrefix : Type := Array U8 20#usize × List U8
def primitive.KeyedPrefix.new (key seed : Array U8 20#usize) (parts : Slice (Slice U8)) :
    Result primitive.KeyedPrefix
def primitive.KeyedPrefix.finish (self : primitive.KeyedPrefix) (suffix : Slice U8) :
    Result (Array U8 64#usize)
def primitive.keyed_blake2b_512_into (key : Array U8 40#usize) (label : Slice U8)
    (parts : Slice (Slice U8)) (_tag : Array U8 64#usize) : Result (Array U8 64#usize)
def primitive.wipe {L : Usize} (_secret : Array U8 L) : Result (Array U8 L)
```

with `Array`, `Slice`, `U8`, `Usize` and `Result` from `Aeneas.Std`. Each
BLAKE2 function returns `ok` of a `Surface.Blake2` function:

- `Seeded` is the seed. It stands for the two states after one compression of
  the seed padded with zero bytes to one block, 64 bytes for BLAKE2s and 128
  for BLAKE2b; both are functions of the seed. `new` returns the seed.
- `short` is `blake2s 32 #[]` of the 64-byte padded seed block, the address and
  the nodes. `long` is `blake2b 64 #[]` of the 128-byte padded seed block, the
  address and the nodes.
- `blake2b_512` and `blake2s_256` are `blake2b 64 #[]` and `blake2s 32 #[]` of
  the concatenated parts.
- `Prefixed` is the bytes of the prefix. It stands for the BLAKE2s-256 state
  that has absorbed them, a function of the prefix. `new` returns the
  concatenated parts, and `finish` is `blake2s 32 #[]` of the prefix followed
  by the suffix. An incremental hash computes the hash of its whole input for
  every split, so this definition has no side condition.
- `keyed_blake2b_512` is `blake2b 64 key` of the seed followed by the
  concatenated parts. The Rust function compresses the key block before the
  message, which is keyed BLAKE2b because the message is never empty: it starts
  with the 20-byte seed.
- `KeyedPrefix` is the key and the bytes of the seed and the prefix. `new`
  returns them, and `finish` is `blake2b 64 key` of these bytes followed by the
  suffix.
- `keyed_blake2b_512_into` is `blake2b 64 key` of the label followed by the
  concatenated parts, whatever the content of `tag`. The Rust function
  compresses the key block before the message and asserts that the label is not
  empty, so the definition fails with `assertionFailure` for an empty label.
  The derivation's label is the 19-byte key label.

`wipe` returns `ok` of the zero array of its length.

The Rust `short` and `long` continue the seeded state with the address and the
nodes and finalize. The definitions are the one-shot hash of the padded seed
block followed by the same bytes. The two agree because the continuation is
never empty (it starts with the 22-byte address), so the seed block is
compressed with the final flag clear and the byte counter at one block, as in
the one-shot hash (RFC 7693 section 3.3). This incremental form is the property
that ENC3 states for `Surface/Blake2.lean`.

`Refinement/Bytes.lean` converts between the two byte representations:
`byte : U8 → UInt8` and `ofByte`, `ofSlice`, `ofArray`, `ofArrays`, `ofSlices`
into `Array UInt8`, and `toArray` from `Vector UInt8 m` into `Array U8 n` when
`m = n`. Its lemmas give both round trips and the sizes.

## Source constraints

Charon extracts any of the crate, but Aeneas translates the two roots, and its
output type-checks without axioms, only while their call graphs avoid the
following constructs.

| Construct | Failure | Form used instead |
| --- | --- | --- |
| a call into `blake2`, `digest`, `typenum` or `generic-array` outside `src/primitive.rs` | `typenum` instance mismatches in Lean; axioms for `slice::from_ref`, `as_flattened`, `AsRef`, `From`; about 90,000 lines of library code | keep every BLAKE2 call in `src/primitive.rs` |
| `Iterator::fold`, `sum`, `zip`, `enumerate`; `RangeFrom` (`1..`) | axioms: the Lean `Iterator` model has no `fold`, `sum` or `zip`, and `RangeFrom::next` and `Sum<&u32> for u32` are unmodelled | `for i in a..b` over `usize` or `u32`, or `while` |
| `iter_mut`, `chunks_exact`, `chunks_exact_mut`, `array::IntoIter` (`for x in array`) | no `Iterator` instance for `IterMut` or `ChunksExactMut`; `array::IntoIter` is an axiom | index the array in a `for` or `while` loop |
| a closure that captures `&mut` and is passed to a combinator, such as `bool::then` with a closure over `&mut Reader` | Lean type mismatch: the `FnOnce` model returns no closure state | `if … { Some(…) } else { None }` |
| a borrowed subslice of an argument kept live across a loop, such as `split_at(N)` before the layer loop of `verify_sized` | Aeneas: "Could not match the contexts" | copy the parts into owned arrays (`hash::truncate`) before the loop |
| an array of borrowed slices built in a function that also contains a loop | Aeneas: "Joining region abstractions containing shared loans whose shared value contains borrows is not supported yet" | build the array in a separate function, as `wots::digit_hash` does |
| `[T; N] == &[T]` | `PartialEq<&[U]> for [T; N]` is an axiom | compare two `[T; N]` |
| a function item passed as an `impl Fn` argument | Aeneas: "Arrow types are not supported yet" | pass a closure, as `wots::smallest_counter` does |
| `u32::count_ones` | no model in the Aeneas library | `wots::count_ones`, the steps that the compiler recognizes as the population count and compiles to the same code |
| `zeroize::Zeroizing` and other types of foreign crates | external types and functions become axioms | write each secret into a slot that the caller owns and wipes (`secret_chain`, `fors_secret`, `derive_secrets`); wipe a slot inside an extracted function with the boundary function `primitive::wipe` (`key_gen`) |
| a value of a type with a `Drop` impl held across a call that may unwind (the key in `key_gen`) | Charon reaches the `Drop` impl, whose calls of `zeroize` become axioms of the template | keep the impl opaque (`extract.sh`); the model has no drops |
| `Option<&mut dyn FnMut() -> u64>` (the clock of `trace::Stopwatch`) | `dyn` types do not translate | the trait `trace::Laps`; the extracted functions are generic in it |
| `vec![x]` with one element | the template declares `core::mem::MaybeUninit` as an axiom | `Vec::from([x])` |
| a constant computed by a `const fn` with a loop | the Lean global is a `loop`, which does not reduce | write the constant out and compare it with the `const fn` in a constant assertion (`DIGIT_BIT_MASKS`, `PUBLISHED_PARAMETER_BLOCK`) |
| a method of an `impl` as a root of the translation | Charon: "`--start-from` does not support inherent impls" | a free function (`sign::sign_honest`) |
| a parameter named as a module of the crate, such as `trace: &mut SignTrace` | Lean reads `trace.SignTrace` as a field of the parameter | another name (`timings`) |
| a cursor `&mut &mut [u8]` advanced with `split_off_mut` | no model | write into `&mut [u8; SIGNATURE_BYTES]` at offsets (`sign_found`) |
| `==` on an enum with a derived `PartialEq` | the derived impl is translated with its intrinsics | `matches!` |

These constructs extract and type-check:

- `core::array::from_fn` with a closure (`hash::message_digest`,
  `wots::digits`). The library has `core.array.from_fn.spec`.
- An `impl Fn(u32, u32) -> Address` argument and the closures passed to it
  (`fold_path`). They become a `core.ops.function.Fn` instance argument.
- `let … else` (`verify_sized`).
- `for … in a..b` over `u32` and `usize`. The library has `IteratorRange.next`
  spec lemmas.
- Const generic parameters (`Seeded::short`). They become implicit `Usize`
  arguments.
- `Vec<Vec<[u8; 20]>>` with `push`, indexing, `Vec::from`, `Vec::with_capacity`
  and `vec![x; n]`; `Box<[u8; 20]>` fields and `Box::new` (`boxed`); a `loop`
  with `break` inside a `for` (`fors_tree`); a generic parameter with a crate
  trait bound (`impl Laps`), which becomes an instance argument; a function
  that returns a struct with a `Drop` impl (`with_seeds`), since the model has
  no drops.

The plan's preference for indexed loops over `array::from_fn` and closure
arguments is a choice that keeps proofs simple, not an extraction requirement.

## Shape of the generated code

- `u8`, `u32`, `usize` become `Std.U8`, `Std.U32`, `Std.Usize` (bounded
  scalars). Literals are written `0#u8`, `20#usize`.
- `[u8; 20]` becomes `Array Std.U8 20#usize`, `&[u8]` becomes `Slice Std.U8`, and
  `Reader<'a>` becomes `Slice Std.U8`.
- Every function returns `Result α`, an interaction tree with the constructors
  `ok`, `fail` and `div`. `Result.match` exposes which one a value is.
  Arithmetic is checked: `start + count` and `bit / 8#usize` are monadic binds.
- A loop becomes `f_loop.body : … → Result (ControlFlow state α)` and `f_loop`,
  which applies `loop` to it.
- `&mut Reader` arguments become returned values. For example,
  `Reader.take : Reader → Usize → Result (Slice U8 × Reader)`.

The entry point is

```lean
zpq_blake2_160.verify.verify (public_key message signature : Slice Std.U8) : Result Bool
```

`hash::bits`:

```lean
def hash.bits_loop.body
  (data : Slice Std.U8) (start : Std.Usize) (count : Std.Usize)
  (value : Std.U32) (bit : Std.Usize) :
  Result (ControlFlow (Std.U32 × Std.Usize) Std.U32)
  := do
  let i ← start + count
  if bit < i
  then
    let i1 ← value <<< 1#i32
    let i2 ← bit / 8#usize
    let i3 ← Slice.index_usize data i2
    let i4 ← bit % 8#usize
    let i5 ← 7#usize - i4
    let i6 ← i3 >>> i5
    let i7 ← lift (i6 &&& 1#u8)
    let i8 ← lift (core.convert.num.FromU32U8.from i7)
    let value1 ← lift (i1 ||| i8)
    let bit1 ← bit + 1#usize
    ok (cont (value1, bit1))
  else ok (done value)

def hash.bits (data : Slice Std.U8) (start : Std.Usize) (count : Std.Usize) :
  Result Std.U32 := do
  hash.bits_loop data start count 0#u32 start
```

## Trusted base

- the Lean kernel, with `propext`, `Classical.choice` and `Quot.sound`;
- the Aeneas Lean library's models of the `core` and `alloc` items the
  extracted functions use (slices, arrays, `Range`, `from_fn`,
  `copy_from_slice`, `to_be_bytes`, `from_be_bytes`, `try_from`, `Vec`);
- Charon and Aeneas;
- rustc (`nightly-2026-11-25` for the MIR that Charon reads; the shipped
  binary is built by the release toolchain) and LLVM;
- the boundary: `src/primitive.rs` computes the definitions of
  `Extracted/TypesExternal.lean` and `Extracted/FunsExternal.lean` (backed by
  the RFC 7693 vectors of `Surface/Blake2.lean`, by the crate's tests of the
  seeded hashes, the keyed prefix, the counter search and the seed derivation
  against one-shot BLAKE2, by the address log of `src/log.rs`, which recomputes
  every digit hash, derived sibling, parameter hash and seed derivation of the
  signer, by the derived seeds that `vectors/` records, and by the generated
  verifier accepting the signatures in `vectors/`; `wipe` is a call of
  `zeroize`);
- for the signer theorems, the reading of `src/sign.rs` around the extracted
  functions ([the full signer](#the-full-signer)): `SigningKey::build` around
  `key_gen`, `SigningKey::sign` around `sign_honest`, and the threads of the
  custody build with the `std` feature, each of which runs `fill_leaves` on its
  chunk;
- the agreement of `Surface/Spec` with `docs/spec.md` (backed by review and the
  Python implementation).
