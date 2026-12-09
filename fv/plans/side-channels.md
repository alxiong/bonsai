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

- Run the signer under valgrind memcheck in CI with the secret key bytes marked undefined.
- Add dudect-style statistical tests.
- Check that the test of a rejected randomizer candidate (`isLive` of its position) and of a rejected digit hash (`qualifies`) reveals the outcome only: the algorithm-level statement leaks the number of rejections, and no bit of a rejected value.
- Lean and Aeneas models remove timing, so this level needs separate tools.

## Not covered

Power analysis and fault injection on the device (see `docs/security.md`), and zeroization (`tests/zeroize.rs`).
