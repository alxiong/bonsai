# Side channels

Part of the [formal verification plan](../PLAN.md). Read with: [lemmas.md](lemmas.md) (PROB1).

The verifier processes only public data: public key, message and signature. Only the signer needs timing analysis.

## Algorithm level (Lean)

The statement has the identifier LEAK. It is proven for the specification: the deterministic part in `Bonsai/Leakage.lean`, for every hash family `H : Hashes Id` and with no oracle, and the probabilistic part in `ROM/LeakageCount.lean`.

### The observation

- **One hash call.** `Obs` is the role of the call, its address (for F, G, H, T and the derived sibling), the primitive, the length of the input in bytes, and for the digit hash and the randomizer the counter that is tried. The primitive fixes the key length. The payload, the key and the output are not part of it.
- **One run.** The run of `sign` with the logging hashes `H.logging` gives the list of evaluated points. `observation S log` reads each point back into a call with the decoder `Enc.decode S` of the public seed and takes its observation, in order. An entry is `none` at a point that is no call of the specification.
- **Memory indices.** A node, a chain value and a secret are each named by the address of the call that computes them (layer, tree, leaf, chain, step, height, index), so the addresses stand for the memory indices.

### The branches of `sign`

The specification is a pure function. Its branches, read from `Surface/Spec/Sign.lean` and the files it imports:

| Branch | Decides | In the call list |
| --- | --- | --- |
| `searchFrom` on the result of an attempt (`acceptsPosition`, `qualifies`) | whether a further attempt follows | yes: the number of attempts |
| `chain`, as many steps as the digit | the number of F calls | yes |
| `prunedSubtree`, height against built height | subtree or derived sibling | yes; both heights are constants of the key mode |
| `signDetail`, `otsSign`, `xmssSign` on an exhausted search | whether the run continues | the statement is about runs that return a signature |
| `subtree`, bit `h` of the selector `x` | which child enters the authentication path | no: both children are computed in either case |

The selectors of `subtree` are the eighteen FORS indices of the digest and the leaf index of each of the three positions. `selectors_sign` shows that they are the fields `forsIndices` and `J` of the public shape below. The call list also determines them: the address of the F call of each revealed FORS secret holds the index, and the address of each digit hash holds the leaf.

This table is a reading of the code and not a theorem. A statement over all branches needs an instrumented semantics of the specification, which is generic only in the monad of the hashes.

### The determinism theorem

`Shape` is what the trace depends on: the key mode, the length of the message, the number $r$ of rejected randomizer candidates, the position J, the eighteen FORS indices, and for each layer the counter and the 53 digits. `leakOf` is the trace of a shape, an explicit list:

1. for each counter $0, \dots, r$: the randomizer at that counter, I and D;
2. the FORS instance at J: for each tree, the secret and the leaf F of each of its 1024 leaves and H at each parent, in the order of `subtree`, then F at the address of the revealed secret; then T on the eighteen roots;
3. for each layer on the path of J: the digit hash at the counters 0 to the counter of the layer, then for each chain its secret and as many steps as its digit, then the tree, which for a regular key is the built slice followed by the derived sibling and the parent at each height above it.

`shape H pk M σ mode r` computes the shape from public data. It evaluates the hashes that the verifier evaluates: the digest for J and the FORS indices, the FORS public key and the root of each layer for the nodes that the layers sign, and the digit hash of each of these nodes at the counter of its layer for the digits. `leak H mode pk M σ r` is `leakOf` of it.

- `observation_sign`: if `sign H sk M` returns `σ`, then `observation sk.S (trace (sign H.logging sk M)) = (leak H sk.mode sk.publicKey M σ (rejected H sk M)).map some`. `rejected H sk M` is the counter of the accepted randomizer. No entry is `none`: every evaluation is a call of the specification.
- `rejected_custody`, `observation_sign_custody`: a custody key rejects no candidate, so its trace is `leak H .custody pk M σ 0`.
- `observation_sign_congr`: two keys of one mode and one public key that sign `M` with the same signature and reject the same number of candidates have the same trace, whatever their secrets.
- `observation_sign_depends_on_message`: the trace is not a function of the signature and the count alone for every hash family.

**What the trace depends on.** The public key and the message enter through the digest and the length of the message (`leak_head`: the first call has `44 + |M|` input bytes). The message is needed: under a hash family that ignores its inputs, two messages of different lengths have the same signature and the same count, and different traces (`observation_sign_depends_on_message`). The key mode enters through the trees: a custody key builds full trees. The signature enters through the hash calls of the verifier and not through its bytes alone: the number of steps of each chain is a digit of the digit hash, which the signature does not contain. Apart from these public values, the trace depends on $r$ only.

### PROB1 for the leaked count

In the random-oracle model, the accepted digest of the randomizer search of a regular key is independent of the count and of the accepted randomizer, and uniform on the $2^{503}$ digests with a live position (`liveWeight`). `ROM.Leakage.prEvent_search_digest` states it for the search with the hashes of the signing oracle, from every state $s$ of the oracle, every start counter and every number of candidates:

```math
\Pr[P \wedge D = d] = \Pr[P] \cdot \mathrm{liveWeight}(d)
```

for every event $P$ on the accepted counter and the accepted randomizer that holds only at randomizers at which $s$ caches no live digest. `prEvent_findRandomizer_count` is the case of `findRandomizer` with $P$ = "exactly $n$ candidates are rejected". `prEvent_findRandomizer_count_fresh` has no exception: from a state that caches no live digest for the key, $\Pr[\text{count} = n \wedge D = d] = \Pr[\text{count} = n] \cdot \mathrm{liveWeight}(d)$.

- **The exception.** An acceptance at a randomizer with a cached live digest is not covered. In a final state that is not dirty, its probability is at most the $K$ of `ROM.Coverage.prEvent_search_le`, and the dirty states are the pair events of the regular coverage bound ([FORS coverage](proof-coverage.md)).
- **Not proven.** The independence of the count and the accepted randomizer. It does not hold from every state: with a live digest prepared at one randomizer, the ratio of the joint probabilities at that randomizer and at a fresh one depends on the count, by a factor of relative size $n/2^{160}$ (the header of `ROM/LeakageCount.lean` gives the computation).

### What the statement does not cover

- The time and the memory accesses of BLAKE2, and of the pure functions between two calls (`bits`, `digits`, `qualifies`, `isLive`, `forsIndices`, the byte encodings).
- Caches, the processor and the compiler.
- The implementation. The Rust signer is not shown to make these calls; the address check A4 compares its hash calls with those of the specification on test runs ([address uniqueness](address-uniqueness.md)).
- Runs that return no signature (an exhausted search).

## Implementation level

The Lean and Aeneas models have no time, so this level uses two separate tools: the constant-time check, which runs the signer under valgrind memcheck with the secrets undefined, and dudect-style statistical tests.

### The constant-time check

`src/ctgrind.rs` is a module of the unit-test build. Its test `regular_key` builds a regular key and signs two messages; `custody_key` builds a custody key and signs one. Both mark the 40-byte secret K undefined before key generation, and mark undefined again the tag from which `derive_secrets` cuts SK.seed and SK.prf. Each marking alone gives the same reports. Memcheck then reports every conditional branch, conditional move and memory address that depends on a value computed from these secrets.

**Declassification.** A value that LEAK makes public is marked defined where it becomes public, and no other value is. By `observation_sign`, the trace is `leak H mode pk M σ r`, a function of the public key, the message, the signature and the fields of `Shape`. Each point below is a claim that its value is public:

| Point | Value | Clause of LEAK | Where it is marked |
| --- | --- | --- | --- |
| D1 | the public key root | `pk`, an argument of `leak` | the copy that `SigningKey::public_key` returns, after key generation; the key's own copy at its next read, the message digest of the first randomizer candidate |
| D2 | the accepted randomizer R | the first field of `σ`; `shape` reads `J` and `forsIndices` from its digest | before its digest is computed, so that the digest, a function of R, `pk` and M, is defined too |
| D3 | the outcome of the live test of each rejected randomizer candidate | `Shape.rejected` | suppression `rejected-randomizer`: the branch at `src/sign.rs` line 274 |
| D4 | the outcome of the `qualifies` test of each digit hash, and the words of the qualifying one | `Shape.counters` (the number of tests is the counter plus one) and `Shape.digits` | suppression `digit-hash-outcome`: the branch at `src/wots.rs` line 116; the words before that branch |
| D5 | the signature | `σ`, an argument of `leak` | the bytes that `SigningKey::sign` returns. The signer writes them into a buffer that it reads only to return them. |

The suppressions are in `tests/ctgrind/declassify.supp`. A suppression of a conditional branch at one source line declassifies the outcome of that branch and nothing else. The other points are valgrind client requests. They are issued from hooks of the address log (`src/log.rs`): the message digest, the counter search and the derivation of the secret seeds pass their values on to `src/ctgrind.rs`, which does nothing unless one of its tests runs on the calling thread. A client request is the instruction sequence of `valgrind.h`, issued with `asm!`. Builds without tests forbid unsafe code; test builds deny it, and `src/ctgrind.rs` allows it.

The signed nodes, the FORS public key and the roots of the two lower trees on the path, are public too: `shape` computes them. The check does not mark them, because no hook sees them before the counter search absorbs them. D4 marks the only branch that depends on them.

**The outcome only.** `tests/ctgrind/run.sh` reads from valgrind how often each suppression matched and compares the number with the count of the test: D3 must match once per rejected candidate, and D4 once per digit hash. A test that branched a second time on the bits of a rejected value, or used them as an address, would fail. With the passing check, the live test and the `qualifies` test reveal their outcome and no other bit of a rejected value.

**Build.** The script builds the unit tests with the release profile and debug information, as consumers build the signer. With overflow checks, as in the default dev and test profiles or a release profile that enables them, `count_ones` (`src/wots.rs` line 197) compiles to one compare-and-branch per call, 15 per digit hash, which checks that `x - ((x >> 1) & 0x5555_5555)` does not underflow. Memcheck reports these branches. The subtraction never underflows, so the branch is never taken, and it reads the digit hash, a function of the signed node and the counter, which LEAK makes public. `x.wrapping_sub(...)` would remove the branch without changing a value; it changes `src/wots.rs` and its extracted model, and is not applied.

**Results.** Both tests pass with valgrind 3.28 on x86-64, and `regular_key` also with the valgrind package of Ubuntu 24.04. Memcheck reports no error outside the two suppressions: key generation of both modes, BLAKE2 (the crate `blake2` 0.10.6), the counter searches, `sum_of_digits` and `count_ones`, the handling of `Zeroizing` values, and the tree builders branch on no secret-derived value and use none as an address. The suppressions matched as often as the tests count:

| Test | Rejected candidates (D3) | Digit hashes (D4) | Time under memcheck |
| --- | --- | --- | --- |
| `regular_key`, two signatures | 332 | 20,396 | 3 s |
| `custody_key`, one signature | 0 | 6,326 | 102 s |

A branch on a secret byte, added to the test for a trial, fails the run.

**What the check does not cover.** It runs the unit-test build, whose code has the hooks of the address log; the library build has the same code without them. It checks one key and one or two signatures per mode on x86-64. Memcheck sees branches, conditional moves and addresses, not instructions whose time depends on their operands, and not the cache behaviour that addresses cause.

### CI

The job **Constant-time check under valgrind** of `.github/workflows/ci.yml` installs valgrind from the Ubuntu archive and runs `tests/ctgrind/run.sh regular_key custody_key`.

### The dudect tests

`examples/dudect.rs` is a timing test in the style of dudect. It runs by hand:

```text
cargo run --release --features trace --example dudect -- <test> [measurements] [seed]
```

Each measurement times one call of `SigningKey::sign`. The classes are interleaved at random. Class 0 is a fixed key and a fixed message. Class 1 is a second fixed input: a random message under the same key (`custody-message`, `regular-message`), or a random message under another key (`custody-key`, `regular-key`). The comparison is Welch's t-test on all measurements and on those below each of the 100 percentiles of dudect, and a test passes while the largest |t| is below 4.5.

**Holding the public work fixed.** By LEAK, the time of a signature may depend on the public data. The work varies with two public counts: the number of digit hashes of the counter search, one BLAKE2s compression each, and the number of rejected randomizer candidates, three BLAKE2b compressions each. All other hash calls are the same in number for every key of a mode and every message of one length, since the digits of a layer add up to a constant. The test reads the two counts with the counters of the `trace` feature. It fits the time to an affine function of the counts on 400 candidate inputs, chooses as class 1 a candidate whose counts are within 96 digit hashes and 16 rejected candidates of those of class 0 (about 9 µs and 7 µs), and compares the residuals of the fit. Without the matching the test measures the public difference: in a first version, with class 1 drawn from random messages, the t of the raw times of `regular-message` was 34 after 3,200 measurements.

**Results.** On an AMD Ryzen 7 PRO 8840HS laptop that other jobs shared, pinned to one CPU, with 12,800 measurements per test (a signature takes about 25 ms with a custody key and 15 ms with a regular key):

| Test | Run | Uncropped t of the residuals | Largest \|t\| over the crops |
| --- | --- | --- | --- |
| `custody-message` | 340 s | −0.67 | 2.15 |
| `custody-key` | 379 s | 0.06 | 1.70 |
| `regular-message` | 208 s | −2.55 | 2.77 |
| `regular-key` | 224 s | −0.03 | 1.89 |

All four pass. The standard error of the difference of the means is 10 µs to 15 µs; the noise of the machine is about 0.2 ms to 1 ms per signature. An A/A run (`DUDECT_POOL=0`: both classes sign the same input) gives 1.86 after 6,400 measurements.

**A pool of inputs in class 1.** With class 1 drawn from 16 matched inputs (`DUDECT_POOL=16`), every test fails in the lowest crops: largest |t| 6.92, 8.45, 13.87 and 22.14 after 12,800 measurements, while the uncropped t of the residuals ends between −0.67 and 0.98. In each of the four tests the fixed input of class 0 is faster in the lowest percentiles than each of the 16 inputs of class 1, by 2 µs to 20 µs, and the medians differ in both directions. The fixed input runs half of the time and each pool input one time in 32. With one input on each side, which run equally often, the same machine gives the results above; so the cropped tests with a pool measure how often an input runs, and not its secrets. This is why class 1 is one input.

**What the tests do not cover.** They compare one fixed input with one other on one machine. On the shared laptop the uncropped test detects a difference of the means of about 4.5 standard errors, 45 µs to 70 µs; the cropped tests detect smaller differences that show in the low percentiles. The `trace` feature adds an atomic counter increment to each hash call, in both classes. CI does not run the tests: a run takes minutes, and its result depends on the load of the machine.

## Not covered

Power analysis and fault injection on the device (see `docs/security.md`), and zeroization (`tests/zeroize.rs`).
