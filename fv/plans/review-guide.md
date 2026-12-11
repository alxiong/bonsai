# The roadmap as a review guide

Part of the [formal verification plan](../PLAN.md). Read with: `fv/sphincs-roadmap.typ` (Figure 1, Tables 1, 2 and 4), [proof-direct.md](proof-direct.md).

## Anchors

Autoformalization can go wrong silently: a lemma can be proven about the wrong object, or a hop can be bounded by a term that does not match the published argument. A reviewer checks the Lean statements against four anchors in [Notes]:

- **Figure 1:** the nodes and the edges, that is, which result is used to prove which.
- **The hop table of T6** (with Figure 5): the game sequence, and the event that each hop removes.
- **Table 2:** the target counts $q_1$ to $q_8$.
- **Table 1:** what each notion is responsible for (its "Protects" column). When a Bonsai bound differs from the SPHINCS+ one, or a new term appears, Table 1 is the reference for which event must absorb the difference.

Bonsai departs from SPHINCS+ in the ways listed in Table 4 of [Notes] and in [Bonsai departures](#bonsai-departures). A departure that is in neither is a finding: either the specification changed or the formalization is wrong.

The anchors guide review. CI gates on the theorem statements and their premises ([CI](#ci)), not on the shape of the proofs.

## Node map

"Parametric" means the theorem is stated for every parameter set, with an abstract encoding that has the L1 property, as in [BDGHMS23]. "Finish" says which finishes use the node.

| Node | Statement | Bonsai counterpart | Lean | Finish |
| --- | --- | --- | --- | --- |
| L1 | encoding antichain | fixed-sum slice (53, 8, 232), leading bit zero | `Roadmap.L1` (parametric), `Bonsai.L1_wotsC` | all |
| L2 | chain composition | same | `Roadmap.L2` | all |
| CHAIN | chain extraction, inside the proof of T1 (Figure 4 of [Notes]) | same | `Roadmap.Chain` | all |
| L3 | Merkle path extraction | same | `Roadmap.L3` | all |
| L3P | — | path through a pruned region (regular mode) | `Bonsai.L3P` | all, regular mode |
| L4 | hypertree extraction | heights 8, 8, 16 as a list | `Roadmap.L4` | all |
| L5 | FORS extraction | $k = 18$, all trees opened | `Roadmap.L5` | all |
| G−1 to G4 | the hops of T6 | G−1 added for key derivation | direct finish: `ROM.KeyHops` (G−1 to G2), and the events of the later hops on `ROM.directRun` ([the assembly](proof-direct.md#the-assembly)) | all |
| T1, T2 | WOTS-TW, one and $d$ instances | WOTS+C through T8; uniform secrets, as in [BDGHMS23], with $w - 2$ SM-UD terms | `Roadmap.T1` (the extraction for one instance), `Roadmap.WotsGames` (games and reductions), `Roadmap.T2Hybrid`, `Roadmap.T2Final`, `Roadmap.T2` | compositional |
| T8 | WOTS+C adds one S-TCR(+C) term | digit hash G | `Roadmap.T8` (definitions), `Roadmap.T8Proof`; at Bonsai `Bonsai.Collection`, `Bonsai.WotsBound` | compositional |
| L6, L7 | PRE from SPR and DSPR; FORS secrets | L7 is stated for T-openPRE of a member of a collection, and L6 is its case without opening | `Roadmap.L6`, `Roadmap.L7` | compositional |
| T6 | SPHINCS+ EU-CMA | T6-B: the bound of `Bonsai/T6BMain.lean`, with G−1 for the key derivation, one PRF term for SK.prf, A-PREU-H, A-STCR-G, six SM-UD terms, and the exhaustion term | `Bonsai.T6B*` (`advantage_le`), `ROM.T6B`; `Roadmap.T6` is a header | compositional |
| B1 to B5 | generic bounds | at $n = 160$; B1 also for S-TCR(+C) | `ROM.B1`, `ROM.B2`, `ROM.B4`, `ROM.B5`; B3 is `ROM.CoverageBound` and `ROM.CoverageRegularBound` | compositional; B3 also direct |
| B6 | THF from the hash | idealized: the declaration `Surface/Oracle.lean`; B6-C: the compression model `Surface/Compression.lean` and the simulation bound ([stretch-b6.md](stretch-b6.md)) | `Surface.Oracle`, `Surface.Compression`, `ROM.B6C.simulates` | all |
| T7 | security level | the bound of each finish | `ROM.Assembly`, `ROM.SharedAssembly`, `ROM.SharedPrfAssembly`, `ROM.T7B` | — |

## Bonsai departures

Each row is a row of Table 4 of [Notes], with what it changes in the Lean development.

| Bonsai change | Node or hop | Lean consequence |
| --- | --- | --- |
| Seeds derived from K, mode, role and BLAKE2b(P) | new hop G−1 before G0 | a key-guess event (direct); PRF term A-PRF-K (compositional) |
| WOTS+C | T1 and T2 become T8 | L1 for the fixed-sum slice; a digit-hash event (direct); term A-STCR-G (compositional) |
| Smallest-counter rule | D2 (one query per address), D14 (DIST) | hypothesis on the signer; lemma OTS2; signer refinement ([refinement with Aeneas](rust-refinement.md#refinement-with-aeneas)) |
| Digit hash G shares type 0 and words (leaf, 0, 0) with chain step 0 | D4 (tweak-disjoint oracles) | none for the direct finish (different input bytes); for the compositional one the tweak of the collection is (role, address) (`Surface.Notions.Tweak`, RB-T8 resolved) |
| Two-stage digest D(I(·)), 212 bits | hop G2 → G3 (ITSR) | PROB5; term $q^2/2^{513}$ |
| Regular keys grind R until J is live | hops G1 → G2 and G2 → G3 | PROB1, PROB3 |
| Derived siblings (regular) | L3, L4 become L3P | a preimage event at a pruned address; terms A-PRF-SIB and A-PREU-H (compositional) |
| Heights 8, 8, 16 | Table 2 | counts only ([target counts](#target-counts)) |
| Budget $2^{21}$ / $2^{28}$ | B3 | $q_s$ in NUM2 |
| One public seed per key | O1 | hypothesis |
| Simple instantiation over BLAKE2, truncated | B6 | the declaration in `Surface/Oracle.lean` ([the random-oracle declaration](assumptions.md#the-random-oracle-declaration)); stretch goal B6-C ([stretch-b6.md](stretch-b6.md)) |
| Exhausting a counter ends signing without a signature | game semantics | `sign` returns `none`; PROB2 bounds the probability; the refinement maps a Rust panic to `none` ([refinement with Aeneas](rust-refinement.md#refinement-with-aeneas)) |

## Target counts

Table 2 of [Notes] bounds each count by a formula in the parameters. The identifier of these bounds is COUNTS. `Roadmap.Counts` defines each count as the number of objects it counts, a sum over hypertree layers or a product of instances, trees and leaves, and proves the bounds for every parameter set with positive layer heights, $k$ and $\mathit{len}$, and $w \ge 2$. The same definitions are evaluated at the parameters of SLH-DSA.

- $q_1$, $q_2$, $q_3$, $q_4$, $q_6$ and $q_7$ are strictly below their formulas.
- $q_5 = 2^h$ and $q_8 = k \cdot 2^{h+a}$ exactly, so Table 2 bounds them with $\le$.
- $q_7 = k \cdot 2^{h+a}$ exactly, the count of [HK22] equation 10, half of the formula of Table 2.
- $q_3$ counts $w - 1$ steps per chain.

The values at Bonsai's parameters, from the formulas of Table 2:

| Count | Formula | Bonsai | Event or notion (Table 1) |
| --- | --- | --- | --- |
| $q_1$ | $2^{h+1}(k \cdot 2^a + \mathit{len})$ | $\approx 2^{47.2}$ | secrets from SK.seed |
| $q_2$ | $2^{h+1}\,\mathit{len}$ | $\approx 2^{38.7}$ | chain values at signature positions |
| $q_3$ | $2^{h+1}\,\mathit{len}\,w$ | $\approx 2^{41.7}$ | chain-step collisions |
| $q_4$ | $k \cdot 2^{h+a+2}$ | $\approx 2^{48.2}$ | Merkle collisions |
| $q_5$ | $2^h$ | $2^{32}$ | FORS public-key collisions |
| $q_6$ | $2^{h+1}$ | $2^{33}$ | one-time public-key collisions |
| $q_7$ | $k \cdot 2^{h+a+1}$ | $\approx 2^{47.2}$ | FORS-leaf collisions |
| $q_8$ | $k \cdot 2^{h+a}$ | $\approx 2^{46.2}$ | unopened FORS secrets |

Bonsai adds four counts:

| Count | Value | Event or notion |
| --- | --- | --- |
| $q_K$ | 2 | key derivation from K (hop G−1) |
| $q_G$ | $< 2^{h+1}$, one per one-time key | digit-hash matches |
| $q_{\text{sib}}$ | $7 + 2^9 + 2^{16}$ (regular) | derived siblings |
| $q_s \cdot$ candidates | about 512 candidates per regular signature | randomizers |

The number of WOTS instances is $2^{32} + 2^{24} + 2^{16} < 2^{33}$.

[HK22] states $q_7 < 2^{h+1}kt$ in Theorem 3 but uses $2^h kt$ in equation 10. `Roadmap.Counts` proves $q_7 = 2^h kt$ (`q7_eq`).

In the classical ROM with distinct tweaks, the bounds of the collision and preimage events do not depend on the counts. So the counts affect the reductions of the compositional finish and any quantum statement, but not the direct finish.

The adversaries of T6-B meet these counts at Bonsai's parameters, in every outcome of their first stage and in both key modes ([target counts](proof-compositional.md#target-counts)): $q_4$ to $q_8$ for SM-TCR and T-openPRE (`Bonsai/T6BCounts.lean`, `Bonsai/T6BCountsOpen.lean`), $q_{\text{sib}}$ for SM-PRE with uniform targets (none for a custody key), and for the WOTS+C term $q_G$ instances and S-TCR(Prop) targets, $q_2$ SM-UD and SM-PRE targets and $q_3$ SM-TCR targets (`Bonsai/T6BCountsWots.lean`, through `Roadmap/WotsCounts.lean`). The PRF adversary for K makes at most $q_K$ function queries, and the ITSR adversary at most $q_s$ ITSR queries (`Bonsai/T6BQueries.lean`). The PRF adversary for SK.seed asks its function oracle at most at $q_1$ distinct inputs, and the PRF adversary for SK.prf at most at $q_{\text{sib}}$ distinct inputs of derived siblings (none for a custody key) and at $q_s$ (custody) or $2^{32} q_s$ (regular) randomizer candidates (`Bonsai/T6BQueriesPrf.lean`).

## CI

**Gating checks:**

1. **Reviewed statements.** `fv/REVIEWED` records a hash of each file in `Surface/` and of the six hand-written files that the refinement statements depend on: `Refinement/Refinement/Statement.lean` and `SignerStatement.lean`, `Refinement/Refinement/Bytes.lean` and `Values.lean` (the conversions of the statements, such as `ofSlice`, `node` and `seedsOf`), and `Refinement/Extracted/TypesExternal.lean` and `FunsExternal.lean` (the definitions of the BLAKE2 boundary). CI fails when one of these files changes and the record does not. Updating the record is the reviewer's sign-off on the new definitions and statements.
2. **Release theorems.** `Audit.lean` registers each release theorem with the command `#release thm : Statement`, which fails the build unless:
   - `Statement` is a proposition whose head is one of the release statements `Completeness`, `CustodyBound` and `RegularBound` of `Surface/Statements.lean`, or `CustodyBoundC` and `RegularBoundC` of `Surface/Compression.lean`, each declared in its file, applied to closed arguments (no free variables, metavariables or `sorryAx`), and the type of `thm` is that statement. The other definitions of the two files are not accepted: `Bound` and `BoundC` hold for every scheme with $\eta = 1$ or with an infinite constant;
   - `thm` is a theorem with no hypotheses of its own and no universe parameters. The premises of a release statement are inside the definition: `Statements.Bound` quantifies over the adversary and assumes the signing budget `qs ≤ signingBudget mode` and `Adversary.QueryBound`. `Surface/Assumptions.lean` lists everything that a release statement assumes;
   - every axiom of `thm` is one of `propext`, `Classical.choice` and `Quot.sound`. This excludes `sorryAx`, every project `axiom`, and the per-use axioms that `native_decide` and `bv_decide` add in Lean v4.36 (`<decl>._native.native_decide.ax_…`, `<decl>._native.bv_decide.ax_…`), which replace the `Lean.ofReduceBool` of earlier versions.

   The release theorems are `completeness`, with statement `Statements.Completeness`, and the security theorems `custody_release` and `regular_release`, with statements `Statements.CustodyBound` and `Statements.RegularBound` at the constants of [the assembly](proof-direct.md#the-assembly). `custody_release_shared` and `regular_release_shared` have the same two statements at the constants of the shared-budget finish with the query keyed by SK.prf on a budget of its own, $c = \tfrac{25}{8} + 2/2^{160}$ (about 158.36 bits) and $c = \tfrac{59}{16} + 2/2^{160}$ (about 158.12 bits). `custody_release_shared_prf` and `regular_release_shared_prf` have them with that query on the shared budget, $c = \tfrac{17}{8} + 2/2^{160}$ (about 158.91 bits) and $c = \tfrac{45}{16} + 2/2^{160}$ (about 158.51 bits) ([what is proven](proof-shared-budget.md#what-is-proven)). `custody_releaseC` and `regular_releaseC` have the statements `Compression.CustodyBoundC` and `Compression.RegularBoundC` of the compression model of B6-C, at the constants of `custody_release_shared_prf` and `regular_release_shared_prf` with the loss of B6-C added to $\eta$ ([B6 as a theorem](stretch-b6.md#in-lean)). The check does not judge the constants: they are finite by their type, and a statement with $c \cdot c_0 \ge 2^{160}$ is true of every scheme, so the reviewer reads the values in the line that the check logs.

   `verify_refines` mentions the extracted Rust code, so it lives in the package `fv/Refinement/`, which `fv/` does not depend on. Its type is `Refinement.VerifyRefines` of `Refinement/Refinement/Statement.lean` ([refinement with Aeneas](rust-refinement.md#refinement-with-aeneas)). That package's `Refinement/Refinement/Audit.lean` registers it with `#refinement_release verify_refines : VerifyRefines`, which fails the build unless `VerifyRefines` is a definition of type `Prop` in `Refinement.Statement` or `Refinement.SignerStatement`, the type of `verify_refines` is that constant, with no hypotheses and no universe parameters, its axioms are among `propext`, `Classical.choice` and `Quot.sound`, and no module of the package's libraries `Extracted` and `Refinement` declares an `axiom`. It logs one line `release: Refinement.verify_refines : Refinement.VerifyRefines — axioms: …` that also lists the modules checked. The same command registers the signer theorems `counter_refines`, `digit_sum_refines`, `signed_node_refines`, `sign_refines`, `sign_encodes`, `key_build_refines`, `leaf_chunks_refine`, `key_gen_refines` and `signer_refines`, with the statements `CounterRefines`, `DigitSumRefines`, `SignedNodeRefines`, `SignRefines`, `SignEncodes`, `KeyBuildRefines`, `LeafChunksRefine`, `KeyGenRefines` and `SignerRefines` of `Refinement/Refinement/SignerStatement.lean`.
3. **No `sorry`.** No file of `fv/` outside `Refinement/` contains `sorry` outside comments. An open statement would be a hypothesis ([mechanism](roadblocks.md#mechanism)), and a release theorem has none (check 2).
4. **ROM line.** The standard-model modules (`Roadmap/`, `Bonsai/`) import neither `Surface/Oracle.lean` nor `ROM/`.
5. **No axiom, no native evaluation.** No file of `fv/` outside `Refinement/` declares an `axiom` or uses `native_decide` or `bv_decide`. Check 2 covers only the release theorems; this check covers every proof.
6. **Tagged modules are audited.** `Audit.lean` imports, directly or transitively, every module with a `@[roadmap "ID"]` tag, so the report of `#roadmap_report` is complete.

**Where the checks run.** `.github/workflows/fv.yml` runs when `fv/`, `vectors/kat.json`, the crate (`src/`, `Cargo.*`) or the workflow changes. The path filter applies to the whole workflow, so a change to the crate alone also runs the first two jobs. It has three jobs:

- **Plan gates (source text)** runs `fv/scripts/ci_checks.py`, which implements checks 1, 3, 4, 5 and 6 on the source text, with comments removed for check 5. `python3 -I fv/scripts/ci_checks.py --update-reviewed` rewrites `REVIEWED` after a review. Only a reviewer runs it, so this job fails from the moment a `Surface/` file changes until the review.
- **Lean build** builds `fv/` with `lake build --wfail`, then runs `lake exe vectors --check ../vectors/kat.json`, which regenerates the test vectors from the specification and fails unless they equal `vectors/kat.json` byte for byte. Check 2 runs in this job: `Audit.lean` is part of the build, and the build log shows one line `release: thm : Statement — axioms: …` per release theorem. After the vector check it installs Rust 1.87, builds the executable `tracedump` and runs the two regular tests of the address check A4, which fail unless the Rust signer makes exactly the hash calls of the specification ([address uniqueness](address-uniqueness.md#the-comparison-of-a4)).
- **Rust verifier refinement** downloads the Aeneas release bundle of `fv/Refinement/README.md`, checked against its sha256, installs the Rust toolchain it pins, and runs `fv/Refinement/extract.sh --check`, which fails unless the generated files of `Refinement/Extracted/` equal a fresh extraction of `src/`. It then builds `fv/Refinement/` with `lake build --wfail`, which includes the package's release check. It restores the Lean build job's dependency cache of `fv/.lake/packages`, which the package shares, and keeps the `aeneas` checkout with its build in a cache of its own.

`.github/workflows/ci.yml` tests the crate. Its job **Kani address proofs** runs `cargo kani` on the five harnesses of the address check A1 with Kani 0.68.0, installed with `cargo install --locked` and `cargo kani setup` rather than through an action, so that every action the workflows run stays pinned by commit hash.

Its job **Constant-time check under valgrind** installs valgrind from the Ubuntu archive and runs `tests/ctgrind/run.sh` for a regular key with two signatures and a custody key with one: the constant-time check of [side channels](side-channels.md#the-constant-time-check). It fails when memcheck reports a branch, a conditional move or an address that depends on the secret key, other than the branches of the two suppressions of `tests/ctgrind/declassify.supp`, or when a suppression matches another number of times than the test counts.

**Theorems that act as sanity checks.** They are part of the build, so they gate like any proof:

- `Roadmap.Counts` bounds each count by its formula in Table 2 for every parameter set ([target counts](#target-counts));
- at [R3.1]'s example parameters ($a = 14$, $k = 22$, $h = 64$, $q_s = 2^{64}$), the bound of NUM2, $\sum_j S(k,j)\, q_s^j / 2^{hj} \cdot 2^{-ak}$, equals $\mathrm{Bell}(22)/2^{308} \approx 2^{-255.999}$: `Numerics.Num2.coverageBound_r31_eq`, with $\log_2$ in $[-256.00, -255.99]$ (`coverageBound_r31_bracket`). The exact per-tree formula of [Notes], about $2^{-256.01}$, is smaller, since $1 - (1 - 2^{-a})^\gamma \le \gamma \cdot 2^{-a}$.

**Advisory report.** The proven nodes carry the attribute `@[roadmap "ID"]` (`Roadmap/Attr.lean`, [Lean components](lean-components.md), item 10). `#roadmap_report` at the end of `Audit.lean` prints into the build log one line `U -> V` for each pair of identifiers such that a constant tagged `V` uses a constant tagged `U`, in the format of `fv/roadmap.edges`, for the reviewer to compare with Figure 1. It sees the tags of the modules that `Audit.lean` imports. Identifiers follow the spelling of the [identifier table](../PLAN.md#identifiers), and `fv/roadmap.edges` uses the same spelling (`T6-B`, `T7-B`). The report also has nodes that Figure 1 does not: ENC, OTS, R, PROB and NUM lemmas, RB-CLASS, COUNTS, FUNC, LEAK, the observation O1 (on the generic collision lemma `ROM.prEvent_honestCollision_le`), DIRECT-COLL and DIRECT. Differences are expected, for example where the direct finish bypasses the red nodes, so this report does not fail the build.
