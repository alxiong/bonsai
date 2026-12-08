# Refinement

The Aeneas refinement of the Rust verifier, and later of the signer
(fv/plans/rust-refinement.md). It is a separate Lake package. `Extracted/` holds
the Lean model of the verifier that Aeneas generates from `src/`, together with
the hand-written definitions of the BLAKE2 boundary. `Refinement/` holds the
proofs.

## Layout

```
fv/Refinement/
  lakefile.toml        -- requires Mathlib, BonsaiFV (path ..) and the Aeneas Lean library
  lean-toolchain       -- leanprover/lean4:v4.36.0, as fv/
  lake-manifest.json   -- exact revisions; every package it shares with fv/lake-manifest.json is identical
  extract.sh           -- regenerates the generated files of Extracted/ from src/; --check compares them
  Extracted/
    Types.lean  Funs.lean        -- generated: the verifier's types and functions
    TypesExternal_Template.lean  -- generated: the boundary type as an axiom; not built
    FunsExternal_Template.lean   -- generated: the boundary functions as axioms; not built
    TypesExternal.lean           -- hand-written: the boundary type
    FunsExternal.lean            -- hand-written: the boundary functions, defined by Surface.Blake2
  Refinement/
    Bytes.lean                   -- conversions between Aeneas and Surface byte types, with lemmas
    Statement.lean               -- the statement VerifyRefines, with no proof
    Convert.lean                 -- conversions of nodes, words, positions; lemmas about Surface.Spec
    Hash.lean                    -- src/hash.rs: reader, bits, addresses, F, H, T, fold_path, digest
    Wots.lean                    -- src/wots.rs: chains, digits, one-time public key
    Fors.lean                    -- src/fors.rs: FORS public key
    Verify.lean                  -- src/verify.rs: layer loop, verify_sized, and verify_refines
    Audit.lean                   -- the release check of verify_refines; no axiom in the package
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
  `Surface.Blake2`, and the proofs import `Surface.Spec`. Lake builds only the
  imported modules of `fv/`, into `fv/.lake/build`.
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
  --opaque 'zpq_blake2_160::primitive' \
  --dest-file bonsai.llbc -- --no-default-features --lib
aeneas -backend lean -split-files -use-lean-modules false -subdir Extracted \
  -no-progress-bar -abort-on-error -dest <tmp> bonsai.llbc
```

- `--start-from` limits the translation to the verifier's call graph.
- `--no-default-features` leaves out `sign`, `std` and `trace`.
- `--opaque` keeps the BLAKE2 boundary module (below) without bodies.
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
`#print axioms Refinement.verify_refines` list `propext`, `Classical.choice` and
`Quot.sound`. The package contains no `axiom`, no `sorry`, no `native_decide`
and no `bv_decide`. The `Refinement` library builds in about 20 seconds.

The generated functions are executable. `(zpq_blake2_160.verify.verify pk m
sig).match` evaluates to `.ok true` on the signatures in `vectors/` and to
`.ok false` on altered ones, in about three seconds per call in the
interpreter.

`Refinement/Audit.lean` gates the build, in the style of `#release` in
`fv/Audit.lean`. `#refinement_release verify_refines : VerifyRefines` fails
unless `VerifyRefines` is a definition of `Refinement.Statement` of type `Prop`,
`verify_refines` is a theorem whose type is that constant, with no hypotheses
or universe parameters, its axioms are among `propext`, `Classical.choice` and
`Quot.sound`, and no module of `Extracted` or `Refinement` declares an `axiom`.
On success it logs one info line that lists the axioms and the modules checked.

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
`Verify.lean` (`node`, `u32`, `PosRel`, `HashesRel`, `pkOf`, `digitDigest`,
`layerOffset`, `layersFrom`) appear only in lemmas.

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
| `fold_path` | `fold_path_loop_spec`, `fold_path_spec` | `foldPath` |
| `inner_hash`, `message_hash`, `message_digest` | `inner_hash_spec`, `message_hash_spec`, `message_digest_closure_spec`, `message_digest_spec` | `Hashes.I`, `messageDigest`, `forsIndices`, `positionJ` |
| `wots::chain` | `chain_loop_spec` | `chain` |
| `wots::digit_hash`, `digits` | `digit_hash_spec`, `digits_closure_spec`, `digits_spec` | `digitHash`, `leadingBitZero`, `digit` |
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

## The BLAKE2 boundary

`src/primitive.rs` holds every call into the `blake2` crate on the verifier's
path:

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
```

`Hashes` holds `pk_seed` and a `Seeded`. F calls `short(&address, &[*value])`,
H calls `short(&address, &[*left, *right])`, T calls `long`, the two
message-digest stages call `blake2b_512`, and the digit hash calls
`blake2s_256`. `short` is always inlined, so F and H hash inputs of a length
fixed at compile time. The signer's other BLAKE2 uses, the keyed BLAKE2b of
`src/backend.rs` and the cached digit-hash prefix of the counter search
(`wots::digit_prefix`, under the `sign` feature), are outside the verifier and
call `blake2` directly.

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
```

with `Array`, `Slice`, `U8`, `Usize` and `Result` from `Aeneas.Std`. Each
function returns `ok` of a `Surface.Blake2` function:

- `Seeded` is the seed. It stands for the two states after one compression of
  the seed padded with zero bytes to one block, 64 bytes for BLAKE2s and 128
  for BLAKE2b; both are functions of the seed. `new` returns the seed.
- `short` is `blake2s 32 #[]` of the 64-byte padded seed block, the address and
  the nodes. `long` is `blake2b 64 #[]` of the 128-byte padded seed block, the
  address and the nodes.
- `blake2b_512` and `blake2s_256` are `blake2b 64 #[]` and `blake2s 32 #[]` of
  the concatenated parts.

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

## The verifier's source constraints

Charon extracts any of the crate, but Aeneas translates the verifier, and its
output type-checks without axioms, only while the verifier's call graph avoids
the following constructs.

| Construct | Failure | Form used instead |
| --- | --- | --- |
| a call into `blake2`, `digest`, `typenum` or `generic-array` outside `src/primitive.rs` | `typenum` instance mismatches in Lean; axioms for `slice::from_ref`, `as_flattened`, `AsRef`, `From`; about 90,000 lines of library code | keep every BLAKE2 call in `src/primitive.rs` |
| `Iterator::fold`, `sum`, `zip`, `enumerate`; `RangeFrom` (`1..`) | axioms: the Lean `Iterator` model has no `fold`, `sum` or `zip`, and `RangeFrom::next` and `Sum<&u32> for u32` are unmodelled | `for i in a..b` over `usize` or `u32`, or `while` |
| `iter_mut`, `chunks_exact`, `chunks_exact_mut`, `array::IntoIter` (`for x in array`) | no `Iterator` instance for `IterMut` or `ChunksExactMut`; `array::IntoIter` is an axiom | index the array in a `for` or `while` loop |
| a closure that captures `&mut` and is passed to a combinator, such as `bool::then` with a closure over `&mut Reader` | Lean type mismatch: the `FnOnce` model returns no closure state | `if … { Some(…) } else { None }` |
| a borrowed subslice of an argument kept live across a loop, such as `split_at(N)` before the layer loop of `verify_sized` | Aeneas: "Could not match the contexts" | copy the parts into owned arrays (`hash::truncate`) before the loop |
| an array of borrowed slices built in a function that also contains a loop | Aeneas: "Joining region abstractions containing shared loans whose shared value contains borrows is not supported yet" | build the array in a separate function, as `wots::digit_hash` does |
| `[T; N] == &[T]` | `PartialEq<&[U]> for [T; N]` is an axiom | compare two `[T; N]` |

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
- the Aeneas Lean library's models of the `core` items the verifier uses
  (slices, arrays, `Range`, `from_fn`, `copy_from_slice`, `to_be_bytes`,
  `try_from`);
- Charon and Aeneas;
- rustc (`nightly-2026-11-25` for the MIR that Charon reads; the shipped
  binary is built by the release toolchain) and LLVM;
- the BLAKE2 boundary: `src/primitive.rs` computes the definitions of
  `Extracted/TypesExternal.lean` and `Extracted/FunsExternal.lean` (backed by
  the RFC 7693 vectors of `Surface/Blake2.lean`, by the crate's tests of the
  seeded hashes against one-shot BLAKE2, and by the generated verifier
  accepting the signatures in `vectors/`);
- the agreement of `Surface/Spec` with `docs/spec.md` (backed by review and the
  Python implementation).
