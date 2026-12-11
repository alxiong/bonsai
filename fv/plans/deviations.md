# Deviations from the plan

Part of the [formal verification plan](../PLAN.md). Read with: the plan file each entry names.

This log records where the implementation differs from the plan as written at commit `b8507c1`. Each entry gives the date, what the plan file said, what the implementation does, the reason, and whether the plan file now states the implementation. A plan file is corrected in place; this log keeps the difference for later inspection.

## Specification files

- **Date:** 2026-12-09.
- **Plan:** [layout.md](layout.md) listed ten files under `Surface/Spec/`: `Params`, `Bytes`, `Address`, `Hash`, `Digest`, `KeyGen`, `Sign`, `Verify`, `Pruning`, `Trace`.
- **Implementation:** fourteen files. The four additions are `Wots.lean` (digits, chains, one-time public key), `Merkle.lean` (`subtree`, `rootFromPath`), `Signature.lean` (the structures and codec of spec section 7) and `Concrete.lean` (the entry points at BLAKE2). The concrete entry points are `Surface.Spec.Concrete.*`; `Surface.Spec.verify` and the other functions are generic in the hash.
- **Reason:** key generation, signing and verification share the one-time and Merkle computations, and the signature codec is used by both signing and verification. The concrete functions give the vectors and the refinement theorem one name per entry point.
- **Plan file updated:** yes, [layout.md](layout.md).

## `Vectors.lean` and the Lake libraries

- **Date:** 2026-12-09.
- **Plan:** [layout.md](layout.md) put `Vectors.lean` in the library `BonsaiSpec`.
- **Implementation:** `Vectors.lean` is only the root of the executable `vectors`. It writes `vectors/kat.json` byte for byte as the Rust generator does, and `vectors --check FILE` compares the generated file with `FILE`. CI runs the check.
- **Reason:** an executable's root has a `main` and belongs to no library.
- **Plan file updated:** yes, [layout.md](layout.md) and [review-guide.md](review-guide.md#ci).

## Plain Lean files, not `module` files

- **Date:** 2026-12-09.
- **Plan:** [layout.md](layout.md) did not say whether files use the module system.
- **Implementation:** all files are plain Lean files. `BonsaiProofs` sets `allowNonModules = true`.
- **Reason:** a `module` file cannot import a plain one, and the proofs import the plain specification. A plain file that imports Mathlib gets a warning unless its library sets `allowNonModules`, and `--wfail` turns the warning into an error.
- **Plan file updated:** yes, [layout.md](layout.md).

## Table 2 counts are bounds

- **Date:** 2026-12-09.
- **Plan:** [review-guide.md](review-guide.md#target-counts) said that `Roadmap.Counts` proves the counts "equal to the formulas of Table 2".
- **Implementation:** each count is defined as the number of objects it counts and proven bounded by its formula. $q_1$, $q_2$, $q_3$, $q_4$, $q_6$ and $q_7$ are strictly below their formulas. $q_5 = 2^h$ and $q_8 = k \cdot 2^{h+a}$ exactly, so the strict $<$ that Table 2 of the notes stated for them does not hold; $\le$ does. $q_7 = k \cdot 2^{h+a}$, the count of [HK22] equation 10. $q_3$ counts $w - 1$ steps per chain.
- **Reason:** Table 2 states bounds, not counts.
- **Plan file updated:** yes, [review-guide.md](review-guide.md#target-counts); Table 2 (`<tab-counts>`), the assumptions table (`<tab-assumptions>`) and L7 of `fv/sphincs-roadmap.typ` now state $q_5 \le 2^h$ and $q_8 \le k \cdot 2^{h+a}$.

## NUM1 value

- **Date:** 2026-12-09.
- **Plan:** [lemmas.md](lemmas.md) quoted the expected trials per layer from `docs/spec.md`: about 4,141.
- **Implementation:** $\lvert S_{53,8,232} \rvert = 352966617337546878494264511422461867248257216$, $p = \lvert S \rvert / 2^{160}$, and $4140.62 < 1/p < 4140.63$, so $4140 < 1/p < 4141$. `docs/spec.md` rounds up.
- **Reason:** NUM1 is the certified value.
- **Plan file updated:** yes, [lemmas.md](lemmas.md). `docs/spec.md` is unchanged.

## [R3.1] sanity check

- **Date:** 2026-12-09.
- **Plan:** [review-guide.md](review-guide.md#ci) said that at [R3.1]'s example parameters the ITSR bound evaluates to about $2^{-256.01}$, the exact per-tree formula of the notes.
- **Implementation:** `Numerics/Num2.lean` proves the $X^k$ bound of NUM2, which at those parameters equals $\mathrm{Bell}(22)/2^{308} \approx 2^{-255.999}$, and brackets its $\log_2$ in $[-256.00, -255.99]$. The exact formula is smaller.
- **Reason:** the sanity check exercises the bound that NUM2 actually uses.
- **Plan file updated:** yes, [review-guide.md](review-guide.md#ci).

## Refinement: no axiom

- **Date:** 2026-12-09.
- **Plan:** [layout.md](layout.md) and [rust-refinement.md](rust-refinement.md) planned exactly one axiom in `Refinement/`: the `blake2` crate equals `Surface/Blake2.lean`.
- **Implementation:** `src/primitive.rs` holds every BLAKE2 call of the verifier and is opaque to Charon. `Refinement/Extracted/TypesExternal.lean` and `FunsExternal.lean` define its type and functions in terms of `Surface/Blake2.lean`. The package contains no `axiom`. The trusted statement is the same in content: the Rust boundary computes these definitions.
- **Reason:** Aeneas accepts hand-written definitions for opaque functions.
- **Plan file updated:** yes, [layout.md](layout.md), [rust-refinement.md](rust-refinement.md) and [open-items.md](open-items.md).

## Refinement: same toolchain, shared packages

- **Date:** 2026-12-09.
- **Plan:** [layout.md](layout.md) described `Refinement/` as a separate package pinned to the Aeneas toolchain, and [open-items.md](open-items.md) left the toolchain choice open.
- **Implementation:** Aeneas at the pinned commit uses Lean v4.36.0 and the same Mathlib revision as VCVio `258e173c`. `fv/Refinement/` is on `fv/`'s toolchain and shares `fv/.lake/packages`. It stays a separate package.
- **Reason:** the pins coincide; a separate package keeps an Aeneas update from moving `fv/`'s pins.
- **Plan file updated:** yes, [layout.md](layout.md) and [open-items.md](open-items.md).

## Refinement: source constraints

- **Date:** 2026-12-09.
- **Plan:** [rust-refinement.md](rust-refinement.md) listed `array::from_fn` and the closure argument of `fold_path` as constructs to remove before extraction.
- **Implementation:** both translate. The constructs that the verifier must avoid are listed in [`fv/Refinement/README.md`](../Refinement/README.md#source-constraints).
- **Reason:** checked against Aeneas `nightly-2026.12.08-0a8562f`.
- **Plan file updated:** yes, [rust-refinement.md](rust-refinement.md) and [open-items.md](open-items.md).

## Location of `verify_refines`

- **Date:** 2026-12-09.
- **Plan:** [rust-refinement.md](rust-refinement.md) put the statement in `Surface/Statements.lean`, and [review-guide.md](review-guide.md#ci) put its release check in `Audit.lean`.
- **Implementation:** the statement mentions the extracted Rust code, which `fv/` does not depend on. It is the `def` `Refinement.VerifyRefines` in `fv/Refinement/Refinement/Statement.lean`, proven in `Refinement/Verify.lean`, and its release check belongs to that package's own audit.
- **Reason:** `fv/` stays independent of Aeneas.
- **Plan file updated:** yes, [rust-refinement.md](rust-refinement.md), [layout.md](layout.md) and [review-guide.md](review-guide.md#ci).

## VCVio probability API

- **Date:** 2026-12-09.
- **Plan:** [lean-components.md](lean-components.md) and [open-items.md](open-items.md) left open whether VCVio has a generic identical-until-bad lemma. The plan files write probabilities as $\Pr[\cdot]$ without naming VCVio's API.
- **Implementation:** the pinned VCVio has no `probOutput` or `Pr[= x | …]`. Probability is measure-based: `𝒟[mx]` and `Pr{let x ← mx}[p x]` in `ℝ≥0∞`. Identical-until-bad exists in several forms.
- **Reason:** VCVio's current API.
- **Plan file updated:** yes, [lean-components.md](lean-components.md#vcvio-map) and [open-items.md](open-items.md).

## `REVIEWED` is not updated by the implementation

- **Date:** 2026-12-09.
- **Plan:** [review-guide.md](review-guide.md#ci): `fv/REVIEWED` records the reviewed `Surface/` files, and updating it is the reviewer's sign-off.
- **Implementation:** as planned. The implementation changes `Surface/` without updating `REVIEWED`, so the CI job "Plan gates (source text)" fails until a reviewer runs `python3 -I fv/scripts/ci_checks.py --update-reviewed`. A red job of that name is therefore the expected state between implementation and review, not a regression.
- **Reason:** the gate is the review.
- **Plan file updated:** yes, [review-guide.md](review-guide.md#ci) states it.

## Gaps in the specification text

- **Date:** 2026-12-09.
- **Plan:** "spec section N" is the reference ([PLAN.md](../PLAN.md#notation)).
- **Implementation:** formalizing `docs/spec.md` exposes three places where its text is less explicit than the Lean specification. `docs/spec.md` is unchanged.
  - Spec section 5 states "Exhausting a counter ends the operation without a signature" only for the randomizer search of step 1. The Lean `sign` also returns `none` when the one-time counter search of step 3 is exhausted, as [assumptions.md](assumptions.md#hypotheses-on-signers-and-game-semantics) says.
  - Spec section 5 step 3 mentions the derived sibling only for the lower layers. By spec section 4 item 3, the top-layer path of a regular signer ends with the seven derived siblings at heights 9 to 15, and the Lean `sign` produces them.
  - The decoder of ENC2 cannot read back every call: a call of the hash T whose public seed equals the message label has the BLAKE2b input of a call of the digest stage I, the overlap that spec section 3 describes. `Bonsai/Enc.lean` proves the collision (`T_point_eq_I`), the round trip for the calls of the key with public seed S, injectivity of `Call.point` within one key with no condition on S, and injectivity across keys except for these T calls ([lemmas.md](lemmas.md)).
- **Reason:** the plan does not change `docs/spec.md`.
- **Plan file updated:** [open-items.md](open-items.md) holds the decision on the first two.

## Signer hypotheses

- **Date:** 2026-12-09.
- **Plan:** [assumptions.md](assumptions.md#hypotheses-on-signers-and-game-semantics) listed three fields of `Surface.SignerHyp`: the smallest qualifying counter, the signing budget, and one public seed per key.
- **Implementation:** `Surface.SignerHyp mode qs` has one field, the budget $q_s \le 2^{21}$ (regular) or $2^{28}$ (custody). The smallest-counter rule and the per-key seed are properties of the experiment: its signer is `Surface.Spec.sign`, and it samples S uniformly and independently of K.
- **Reason:** a property that the experiment has by construction is not a premise. A deployed signer must match the experiment: the Rust signer by refinement (RB-SIGN), the seed by deployment.
- **Plan file updated:** yes, [assumptions.md](assumptions.md#hypotheses-on-signers-and-game-semantics).

## The EU-CMA experiment

- **Date:** 2026-12-09.
- **Plan:** [lean-components.md](lean-components.md#vcvio-map) pointed to VCVio's `SignatureAlg` and `unforgeableExperiment` for the top statement.
- **Implementation:** `Surface.Games.experiment` is written out and works on bytes: the adversary receives the 40 public-key bytes, signing queries are answered with `Option Bytes`, and the forgery is a pair of byte strings checked by the byte-level `verify`. `ROM/Bridge.lean` proves it equal to VCVio's `unforgeableExperiment` for the corresponding `SignatureAlg` (`experiment_eq_unforgeableExperiment`).
- **Reason:** Bonsai's signer can fail, and verification takes bytes; as a `SignatureAlg` the signature type would be `Option Bytes` for forgeries too.
- **Plan file updated:** yes, [assumptions.md](assumptions.md#hypotheses-on-signers-and-game-semantics).

## Hash queries are counted with repetitions

- **Date:** 2026-12-09.
- **Plan:** [goals.md](goals.md) defined $q$ as the number of distinct queries to the BLAKE2 oracles.
- **Implementation:** `Adversary.QueryBound A q qs` bounds every hash query of the adversary followed by the verification of its output, repeated queries included.
- **Reason:** VCVio's query bounds count queries on each execution path. Counting distinct queries would need a memoization argument that is not formalized. A bound on all queries also bounds the distinct ones.
- **Plan file updated:** yes, [goals.md](goals.md) and [assumptions.md](assumptions.md#hypotheses-on-signers-and-game-semantics).

## Completeness is proven in `Audit.lean`

- **Date:** 2026-12-09.
- **Plan:** [layout.md](layout.md) and [lemmas.md](lemmas.md#functional-theorems) put the functional theorems, completeness included, in `Bonsai/Functional.lean`.
- **Implementation:** `Bonsai/Functional.lean` proves completeness for any `H : Hashes Id`, with `.run`. The release form `Surface.Statements.Completeness` is proven in `Audit.lean`.
- **Reason:** `Surface/Statements.lean` imports the oracle declaration, and the ROM line forbids `Bonsai/` to import it.
- **Plan file updated:** yes, [lemmas.md](lemmas.md#functional-theorems).

## The oracle declaration is one dependent-range spec

- **Date:** 2026-12-09.
- **Plan:** [lean-components.md](lean-components.md#vcvio-map) described the four oracles as a sum of four oracle specs, with an inductive query type as the alternative.
- **Implementation:** `Surface.Oracle.hashSpec` is one oracle spec indexed by `Point` (primitive, key where it has one, input bytes), whose answer type `p.Out` is 20 or 64 bytes. `Hashes.oracle` makes each primitive one query.
- **Reason:** an oracle point is already the triple (primitive, key, input bytes) of [assumptions.md](assumptions.md#the-random-oracle-declaration), so one index type is the set of points.
- **Plan file updated:** yes, [lean-components.md](lean-components.md#vcvio-map).

## The extraction events

- **Date:** 2026-12-09.
- **Plan:** [proof-direct.md](proof-direct.md) described four kinds of event, and RB-CLASS a classification of forgeries.
- **Implementation:** `Bonsai.extraction` returns an `Event`, which is `Event.xmss` of an `XmssEvent` at one layer or `Event.fors` of a `ForsEvent`. The events include "honest counter search exhausted" (`XmssEvent.searchExhausted`), bounded by PROB2, and, for regular keys, an H preimage of a derived sibling (`XmssEvent.siblingPreimage`). Both key modes are covered.
- **Reason:** the theorem is deterministic, so it must cover the case where the honest signer has no counter, and regular keys add the event of L3P.
- **Plan file updated:** no; [proof-direct.md](proof-direct.md) and [roadblocks.md](roadblocks.md) are corrected in a later change.

## Extraction on function tables

- **Date:** 2026-12-09.
- **Plan:** [lean-components.md](lean-components.md) item 6 described extraction over traces: compare the forged trace of `Surface/Spec/Trace.lean` with the honest one and find the first divergence.
- **Implementation:** the extraction lemmas and `Bonsai.extraction` hold for an arbitrary hash family `H : Hashes Id`, a function table. `ROM/Bridge.lean` connects the oracle run to them: every specification function is natural in the hashes, the final cache of a run is consistent with a table, and a winning run gives a forgery for that table (`forgery_of_wins`).
- **Reason:** statements over `Hashes Id` are plain functional lemmas, and one bridge serves all of them.
- **Plan file updated:** yes, [lean-components.md](lean-components.md) item 6.

## The release check

- **Date:** 2026-12-09.
- **Plan:** [review-guide.md](review-guide.md#ci), check 2: a release theorem's premises are only the hypotheses of `Surface/SignerHyp.lean`, and `#print axioms` lists exactly `propext`, `Classical.choice` and `Quot.sound`.
- **Implementation:** `#release thm : Statement` in `Audit.lean` requires that `thm` has no hypotheses and no universe parameters of its own, and that its axioms are a subset of the three. The premises, `SignerHyp` included, are inside the `Surface/Statements.lean` definition.
- **Reason:** a premise inside the reviewed definition is checked by review; a hypothesis on the theorem would escape it. An exact list would reject a theorem that does not need all three axioms.
- **Plan file updated:** yes, [review-guide.md](review-guide.md#ci).

## Axioms of decision procedures

- **Date:** 2026-12-09.
- **Plan:** [lean-components.md](lean-components.md) item 8 and [review-guide.md](review-guide.md#ci) named `Lean.ofReduceBool` as the axiom that `native_decide` and `bv_decide` add.
- **Implementation:** in Lean v4.36 each use adds its own auxiliary axiom, `<decl>._native.native_decide.ax_…` or `<decl>._native.bv_decide.ax_…`. The subset check of `#release` rejects them.
- **Reason:** the Lean version changed the mechanism.
- **Plan file updated:** yes, [lean-components.md](lean-components.md) and [review-guide.md](review-guide.md#ci).

## Identifiers COUNTS and FUNC

- **Date:** 2026-12-09.
- **Plan:** the [identifier table](../PLAN.md#identifiers) had no identifier for the target counts or the functional theorems.
- **Implementation:** COUNTS (the bounds of `Roadmap/Counts.lean`) and FUNC (the functional theorems and `completeness`) are identifiers, used by the roadmap tags. `fv/roadmap.edges` spells T6-B and T7-B as the table does.
- **Reason:** every tagged node needs an identifier.
- **Plan file updated:** yes, [PLAN.md](../PLAN.md#identifiers), [lemmas.md](lemmas.md#functional-theorems) and [review-guide.md](review-guide.md#target-counts).

## `completeness` is a release theorem

- **Date:** 2026-12-09.
- **Plan:** [review-guide.md](review-guide.md#ci) listed `verify_refines` and the security theorems as release theorems.
- **Implementation:** `Audit.completeness : Surface.Statements.Completeness` is the first theorem registered with `#release`.
- **Reason:** completeness is a headline statement of `Surface/Statements.lean`, so it gets the same check.
- **Plan file updated:** yes, [review-guide.md](review-guide.md#ci).

## The pilot is a potential argument on one experiment

- **Date:** 2026-12-09.
- **Plan:** [milestones.md](milestones.md) described the pilot as one game hop formalized with VCVio's game-hop lemmas, and [lean-components.md](lean-components.md) item 4 named an up-to-bad lemma as the tool.
- **Implementation:** the pilot bounds an event of the final cache of one experiment. `ROM.prEvent_honestCollision_le` charges each collision to the entry sampled later, through VCVio's potential lemma `OracleComp.expected_credit_of_increments`. There is no second game and no identical-until-bad step.
- **Reason:** a collision at an honest point can be completed by either entry, and the number of earlier entries of a tweak depends on the history. A union bound over queries does not cover the honest samples, whose number is not bounded.
- **Plan file updated:** yes, [proof-direct.md](proof-direct.md#organization-in-lean), [lean-components.md](lean-components.md) and [milestones.md](milestones.md).

## Collision bound: $q/2^{160}$, for entries sampled by honest queries

- **Date:** 2026-12-09.
- **Plan:** [proof-direct.md](proof-direct.md#direct-finish) gave $(q+1)/2^{160}$ per collision class and spoke of honest targets without saying when a cache entry is honest.
- **Implementation:** the bound is $q/2^{160}$, where $q$ is the cost of `Adversary.QueryBound` and already counts the verification of the output. An entry is honest when an honest query sampled it. The bound is false when an entry counts as honest because an honest query read it: the non-honest part can query $q$ points of one tweak and the honest part can then read one of two that collide.
- **Reason:** the proof charges fresh samples. A read of an entry that another owner sampled is not a sample.
- **Plan file updated:** yes, [proof-direct.md](proof-direct.md#ownership-is-by-sampling).

## The honest structure is computed before the adversary runs

- **Date:** 2026-12-09.
- **Plan:** [lean-components.md](lean-components.md) item 3 described one logging handler. No plan file said when the experiment of the proof computes the honest structure at a position that no signing query reached.
- **Implementation:** `ROM.instrumented mode A pre post` has an honest phase `pre` before the adversary and an honest phase `post` after the verification. Both leave the distribution of the transcript unchanged (`ROM.instrumented_transcript_evalDistEq`, with `ROM.run'_bind_const_evalDistEq` for `pre`). The direct finish computes the honest structure of all positions in `pre` (`ROM.structureOn`), so that every honest call of F, G, H and T is sampled by an honest owner (`ROM.exists_cache_of_natural_pre`).
- **Reason:** with a completion phase alone, the adversary or the verification can sample the point of an honest call first, and the entry then has a non-honest owner.
- **Plan file updated:** yes, [proof-direct.md](proof-direct.md#organization-in-lean) and [layout.md](layout.md).

## A fifth address invariant

- **Date:** 2026-12-09.
- **Plan:** [address-uniqueness.md](address-uniqueness.md) listed four invariants of A2: one payload per point, one signed node and one counter per one-time key, one length per role.
- **Implementation:** A2 also checks "one point per node": every node that F, H, T or the digit hash takes enters exactly one (oracle, address), and every secret address hashes one secret seed, which enters nothing else.
- **Reason:** a reused address with the same input is indistinguishable from a recomputation, so the four invariants miss it. Mutation testing found three such bugs that no verifier detects (`fors_secret` without `first`, `wots_secret` without the chain, the derived-sibling address without the tree); the fifth invariant catches them.
- **Plan file updated:** yes, [address-uniqueness.md](address-uniqueness.md).

## The address log is test plumbing

- **Date:** 2026-12-09.
- **Plan:** [address-uniqueness.md](address-uniqueness.md) put the log of A2 behind a test-only cargo feature.
- **Implementation:** the log is compiled in test builds only (`cfg(test)`, `src/log.rs`), fed by the existing trace hooks of `src/trace.rs` and by hooks in `src/sign.rs`. It also records the digest stages I and D, the parameter hash and the three keyed derivations. There is no new cargo feature.
- **Reason:** the trace hooks already sit at every hash call, and `cfg(test)` keeps the log out of every shipped build without a feature to manage.
- **Plan file updated:** yes, [address-uniqueness.md](address-uniqueness.md).

## Position coverage without proptest

- **Date:** 2026-12-09.
- **Plan:** [address-uniqueness.md](address-uniqueness.md) named proptest as the tool of A3.
- **Implementation:** A3 signs at chosen digests through the test-only `SigningKey::sign_digest`, at the edge positions and over a sweep of positions, FORS leaves and messages derived deterministically from BLAKE2b.
- **Reason:** the sweep is reproducible and needs no new dependency.
- **Plan file updated:** yes, [address-uniqueness.md](address-uniqueness.md).

## Refinement: the statement over Aeneas slices

- **Date:** 2026-12-09.
- **Plan:** [rust-refinement.md](rust-refinement.md) stated `verify_refines (pk m sig) : bonsai.verify.verify pk m sig = .ok (Surface.Spec.verify pk m sig)`, proven with one `@[progress]` lemma per function.
- **Implementation:** `Refinement.VerifyRefines` quantifies over `pk m sig : Slice U8`, the Aeneas type of a Rust `&[u8]`, and compares `zpq_blake2_160.verify.verify pk m sig` with `Result.ok (Surface.Spec.Concrete.verify (ofSlice pk) (ofSlice m) (ofSlice sig))`. `ofSlice` (`Refinement/Refinement/Bytes.lean`) reads a slice as the specification's byte string. The lemmas are `@[step]` lemmas.
- **Reason:** the Aeneas model and the specification use different byte types, so the statement needs a conversion, and `Surface.Spec.verify` is generic in the hash functions while `Surface.Spec.Concrete.verify` fixes them to BLAKE2, as the Rust code does. The crate is `zpq_blake2_160`, and the Aeneas library at the pinned commit calls the attribute and tactic `step`.
- **Plan file updated:** yes, [rust-refinement.md](rust-refinement.md).

## Refinement: the package's release check

- **Date:** 2026-12-09.
- **Plan:** [review-guide.md](review-guide.md#ci), check 2: `Audit.lean` registers each release theorem with `#release`.
- **Implementation:** `fv/Refinement/Refinement/Audit.lean` defines `#refinement_release` and registers `verify_refines : VerifyRefines`. It requires the statement to be a `Prop` definition of `Refinement.Statement` and the theorem's type to be that constant, with no hypotheses or universe parameters, and its axioms to be among `propext`, `Classical.choice` and `Quot.sound`. It also fails if any module of the libraries `Extracted` and `Refinement` declares an `axiom`.
- **Reason:** `#release` accepts only statements of `Surface.Statements`, and `Audit.lean` imports the whole formalization. The no-axiom check enforces the package's axiom policy, which the axioms of one theorem do not cover.
- **Plan file updated:** yes, [review-guide.md](review-guide.md#ci) and [layout.md](layout.md).

## Refinement: CI job

- **Date:** 2026-12-09.
- **Plan:** [review-guide.md](review-guide.md#ci) gave `.github/workflows/fv.yml` two jobs, run when `fv/`, `vectors/kat.json` or the workflow changes.
- **Implementation:** a third job, `refinement`, installs the pinned Aeneas release bundle (checked against its sha256) and Rust toolchain, runs `fv/Refinement/extract.sh --check`, and builds `fv/Refinement/` with `lake build --wfail`. The workflow also runs when `src/` or `Cargo.*` changes. The path filter is per workflow, so a change to the crate alone also runs the other two jobs.
- **Reason:** a change to the Rust verifier must fail CI until `Extracted/` is regenerated and the proof still builds. One workflow-level filter is simpler than a per-job filter.
- **Plan file updated:** yes, [review-guide.md](review-guide.md#ci).

## The collision classes of F, H and T share one bound

- **Date:** 2026-12-09.
- **Plan:** [proof-direct.md](proof-direct.md#direct-finish) counted $q/2^{160}$ for each collision class (H, $T_k$, $T_{\mathit{len}}$, F at chain steps and at FORS leaves).
- **Implementation:** `ROM.prEvent_collisionWin_le` bounds the six collision events of these roles by $q/2^{160}$ in total, with the tweak (role, address) under the public seed of the key. The digit hash is not included: the honest signer evaluates several counters at one address.
- **Reason:** a non-honest query has one role and one address, so it is charged once for all classes.
- **Plan file updated:** yes, [proof-direct.md](proof-direct.md#the-collision-classes-of-f-h-and-t).

## The honest structure is `Bonsai.structureAt` at every position

- **Date:** 2026-12-09.
- **Plan:** [proof-direct.md](proof-direct.md#ownership-is-by-sampling) named `ROM.structureOn`, built from `forsSign`, `signedNode` and `xmssSign`, as a candidate.
- **Implementation:** `Bonsai.structureAt` runs `forsSign`, and per layer `xmssTree`, `signedNode` and `otsCounter`; `ROM.honestStructure` runs it at all $2^{32}$ positions in both key modes. The definitions moved to `Bonsai/Calls.lean`, and `ROM/Pilot.lean` no longer defines them.
- **Reason:** `xmssSign` does not build the tree when the counter search is exhausted, and the deterministic lemmas about the structure mention no oracle.
- **Plan file updated:** yes, [proof-direct.md](proof-direct.md#ownership-is-by-sampling) and [layout.md](layout.md).

## The pending register has one field per kind of residual event

- **Date:** 2026-12-09.
- **Plan:** [roadblocks.md](roadblocks.md#mechanism) sketched `Pending mode` with one field per roadblock (R2, B3) and `direct_bound : Statements.Bound mode (c_direct mode)`.
- **Implementation:** `ROM.Pending mode b` has a field `residual` that bounds, for each `Bonsai.ResidualKind`, the probability that the adversary wins by a residual event of that kind in `ROM.directRun`, by a parameter `b kind q qs`, and a field `regularCollision`. `ROM.direct_bound` gives `Statements.Bound mode 1 0 η` with $\eta$ the sum of the `b kind`; `ROM.direct_bound_linear` gives the constant $1 + \sum c_{\text{kind}}$ when each bound is $c_{\text{kind}} \cdot q/2^{160}$ plus a lower-order term. `Pending` is a structure of hypotheses in `ROM/Direct.lean`; `Pending.lean` is unchanged.
- **Reason:** the union bound of the assembly is over the events of the extraction theorem. Hidden freshness, the key guesses and the coverage argument are used inside the bounds of the kinds `hiddenChainValue` and `secretsHonest`, and the bounds are not yet known.
- **Plan file updated:** yes, [proof-direct.md](proof-direct.md#the-assembly); [roadblocks.md](roadblocks.md#mechanism).

## The exhaustion bound is a union over all possible signed nodes

- **Date:** 2026-12-09.
- **Plan:** [lemmas.md](lemmas.md#probability-lemmas-bonsai) stated PROB2 as $(1 - p)^{2^{32}}$ per search, with a union bound over searches.
- **Implementation:** `ROM.prEvent_someSearchExhausted_le` takes, after the public seed is sampled, the union over the $2^{32} \cdot 3$ one-time keys on all paths and all $2^{160}$ nodes that a key could sign. For each pair the search is a fixed set of $2^{32}$ fresh points (`ROM.prEvent_allFail_le_of_fresh`), and the total is $2^{194} \cdot (1 - p)^{2^{32}} \le 2^{-1496310}$. `ROM.prEvent_residualWin_searchExhausted_le` gives this bound for the residual event `searchExhausted` in both key modes.
- **Reason:** the node that a one-time key signs is determined by oracle answers, so the points of its search are not fixed in advance and a union over the searches that occur is not a union over fixed events. The union over all nodes costs 194 bits of an exponent of 1496504 and needs no hypothesis on the order of sampling. The two-phase form without the factor $2^{160}$ (`ROM.prEvent_otsExhausted_le_of_split`) takes the split as a hypothesis.
- **Plan file updated:** yes, [lemmas.md](lemmas.md#probability-lemmas-bonsai) and [milestones.md](milestones.md).

## The digit-hash bound uses a designated-target lemma

- **Date:** 2026-12-09.
- **Plan:** [proof-direct.md](proof-direct.md#direct-finish) counted the digit hash among the collisions at an honest point, where domain separation (R1, R5) makes each query relevant to at most one honest target.
- **Implementation:** `ROM.prEvent_residualWin_digitCollision_le` bounds the residual event `digitCollision` by $q/2^{160}$ in both key modes with `ROM.prEvent_bind_targetHit_le`, not with `ROM.prEvent_honestCollision_le`. The target of a digit-hash address is the digit hash at the accepted counter, designated from the cache at the end of the phase `pre`; the forged call is a later non-honest sample.
- **Reason:** R5 fails for the digit hash G: the honest signer evaluates many counters under one address, so the honest points are not unique per tweak. One target per address comes from the injectivity of the digit-hash address together with OTS1 and OTS2, and the one-directional lemma needs no uniqueness hypothesis.
- **Plan file updated:** yes, [proof-direct.md](proof-direct.md#generic-lemmas-by-kind-of-event).

## The probability that signing fails is not the exhaustion term of η

- **Date:** 2026-12-09.
- **Plan:** [assumptions.md](assumptions.md#hypotheses-on-signers-and-game-semantics) said that PROB2 bounds the probability that a signing query returns `none`, and that this probability enters $\eta$.
- **Implementation:** the exhaustion term of $\eta$ is the bound $2^{-1496310}$ on the residual event `searchExhausted` of the extraction (`ROM.prEvent_residualWin_searchExhausted_le`). That a custody signing query returns `none` is bounded separately, with the same bound (`ROM.prEvent_signed_none_le_of_custody`). For regular keys the probability that the randomizer search is exhausted is not proven.
- **Reason:** a signing query answered with `none` is not an event of the extraction theorem, so the EU-CMA bound does not need its probability. The randomizer search of a regular key evaluates digest points that depend on oracle answers of the search itself, and the bound for $n$ fixed fresh points (`ROM.prEvent_digestRejects_all_le`) does not apply to it directly.
- **Plan file updated:** yes, [assumptions.md](assumptions.md#hypotheses-on-signers-and-game-semantics) and [lemmas.md](lemmas.md#probability-lemmas-bonsai).

## The key hops use oblivious honest storage, not `SecretEncoding`

- **Date:** 2026-12-09.
- **Plan:** [proof-direct.md](proof-direct.md#organization-in-lean) named VCVio's `SecretEncoding.prEvent_realImpl_le_add_mul` as the lemma of the key guesses, with `SecretEncoding` instances for K, SK.seed and SK.prf, the experiment rewritten over derivation queries, and the statement that `first20` of a uniform 64-byte answer is uniform.
- **Implementation:** `ROM/Oblivious.lean` proves the hop for a class of points with a secret part (`ROM.SecretClass`) on the owner-tagged queries of the instrumented experiment: the coupled oracle and the oblivious oracle agree until a non-honest query has the secret part (`QueryImpl.AgreeUntilBad`), and the oblivious oracle stores the class points of honest queries in a side cache whatever their secret part. `ROM/KeyHops.lean` applies it to K, SK.seed and SK.prf (`ROM.prEvent_keyQueried_le`, `ROM.prEvent_seedQueried_le`, `ROM.prEvent_prfQueried_le`). The experiment is not rewritten: `Bonsai.Sim` proves that forcing the secret part of the honest queries is the experiment with that secret. The hops for SK.seed and SK.prf use the point probability $2^{-160}$ of `first20` (`ROM.prEvent_first20_le`), not its uniformity.
- **Reason:** `SecretEncoding` takes a computation over derivation queries that does not mention the secret and starts from the empty cache. The honest queries of the experiment are queries at points, the hops for SK.seed and SK.prf start after the parameter hash is cached, and their secrets are oracle answers of the run. Routing by owner keeps the experiment and its accounting unchanged.
- **Plan file updated:** yes, [proof-direct.md](proof-direct.md#the-key-hops).

## The bounds of SK.seed and SK.prf include the loss of the hop for K

- **Date:** 2026-12-09.
- **Plan:** [proof-direct.md](proof-direct.md#direct-finish) counted $q/2^{|key|}$ for each key guess.
- **Implementation:** on the run of the direct finish, a query keyed by K has probability at most $q/2^{320}$, and a query with payload SK.seed at a call of F of type 5 or 6, or keyed by SK.prf, has probability at most $q/2^{160} + q/2^{320}$.
- **Reason:** SK.seed and SK.prf are answers at points keyed by K. They are hidden from the adversary only in the oblivious run for K, and the transfer to that run costs $q/2^{320}$ (`ROM.prEvent_directRunL_le_obl_add`).
- **Plan file updated:** yes, [proof-direct.md](proof-direct.md#direct-finish).

## The hidden-input classes are queries at the honest input, with expected constant 1

- **Date:** 2026-12-09.
- **Plan:** [proof-direct.md](proof-direct.md#direct-finish) counted $2(q+1)/2^{160}$ per class of preimages with a hidden honest input: the adversary finds the hidden input or another preimage.
- **Implementation:** the residual events `hiddenChainValue` and the unrevealed part of `secretsHonest` are reduced to `ROM.HiddenChainQueried` and `ROM.UnrevealedSecretQueried`: the query log holds the point of the honest call whose payload is the hidden value (`ROM.hiddenChainQueried_of_residualWin`, `ROM.unrevealedSecretQueried_of_unrevealedWin`). Their bounds, `ROM.HiddenChainBound` and `ROM.UnrevealedQueryBound`, are not proven.
- **Reason:** in the extraction theorem these two events say that the forgery contains the honest value itself. The other preimages are the events `chainCollision` and `leafCollision`, which the collision classes of F, H and T already bound.
- **Plan file updated:** yes, [proof-direct.md](proof-direct.md#the-hidden-input-events).

## The split of `secretsHonest` is a theorem beside the pending register

- **Date:** 2026-12-09.
- **Plan:** [proof-direct.md](proof-direct.md#the-assembly) keeps one pending bound for the kind `secretsHonest`, which contains the FORS coverage and the hidden FORS secrets.
- **Implementation:** `ROM/SecretsSplit.lean` defines `ROM.CoveredWin` and `ROM.UnrevealedWin` and proves `ROM.residual_secretsHonest_le`: the field `residual` of `ROM.Pending` at `secretsHonest` follows from `ROM.CoverageBound` and `ROM.UnrevealedBound`, with the sum of their bounds. `ROM.residual_hiddenChainValue_le` does the same for `hiddenChainValue` from `ROM.HiddenChainBound`. `ROM/Direct.lean` and `ROM.Pending` are unchanged.
- **Reason:** `ROM/Digit.lean`, `ROM/Exhaustion.lean` and the new modules import `ROM/Direct.lean` for `directRun` and `ResidualWin`, so the register cannot name their statements. The release assembly applies `ROM.direct_bound` to the fields that these modules derive.
- **Plan file updated:** yes, [proof-direct.md](proof-direct.md#the-assembly).

## The constants of a release statement are finite

- **Date:** 2026-12-09.
- **Plan:** [goals.md](goals.md) spoke of explicit constants $c$ and $c_0$. `Surface.Statements.SecurityLevel`, `CustodyBound` and `RegularBound` took them in `ℝ≥0∞`.
- **Implementation:** the three definitions take `c c₀ : ℝ≥0`. `Surface.Statements.Bound` still takes them in `ℝ≥0∞`, and `ROM.direct_bound` is unchanged. The header of `Surface/Statements.lean` says how to read a release statement.
- **Reason:** in `ℝ≥0∞` the statement `CustodyBound ⊤ 1 0` is true of every scheme, and so is any statement whose constant evaluates to `⊤`, such as `1 / 0`. A release theorem at such a constant would pass the release check. A finite type excludes it.
- **Plan file updated:** yes, [goals.md](goals.md).

## The release checks accept less

- **Date:** 2026-12-09.
- **Plan:** [review-guide.md](review-guide.md#ci): `#release` accepts a statement whose head is declared in `Surface/Statements.lean`; `fv/REVIEWED` records the files of `Surface/`; `ci_checks.py` implements checks 1, 3 and 4.
- **Implementation:**
  - `#release` accepts only the heads `Completeness`, `CustodyBound` and `RegularBound`.
  - `fv/REVIEWED` also covers `Refinement/Refinement/Statement.lean`, `Refinement/Refinement/Bytes.lean`, `Refinement/Extracted/TypesExternal.lean` and `Refinement/Extracted/FunsExternal.lean`.
  - `ci_checks.py` has two more checks: no `axiom`, `native_decide` or `bv_decide` in any file outside `Refinement/`, and every module with a `@[roadmap]` tag is imported by `Audit.lean`.
- **Reason:** `Statements.Bound mode c c₀ η` alone is true of every scheme with `η = 1`, so a theorem of that type passed the release check without being a security statement. The statement `VerifyRefines`, the conversion `ofSlice` and the definitions of the BLAKE2 boundary are trusted and were outside the review gate. The axiom policy of [layout.md](layout.md) was checked only for release theorems. `Bonsai/Prob.lean` and `ROM/Exhaustion.lean` carried roadmap tags that the report did not see.
- **Plan file updated:** yes, [review-guide.md](review-guide.md#ci) and [layout.md](layout.md).

## The collision events name only calls that the key builds

- **Date:** 2026-12-09.
- **Plan:** [proof-direct.md](proof-direct.md#statements-still-to-prove) planned, for the collision classes of regular keys, a phase before the adversary that also evaluates the subtrees outside the built slice, with the classification of its calls.
- **Implementation:** the events are narrower instead, and the phase is unchanged. `Bonsai.L3P.pruned_fold_cases` states that its collision is at a node of the built slice or at a leftmost node above it. `Bonsai.XmssEvent.treeCollision` has the new field `slice`, and `Bonsai.PathCall` has the conditions `slice` (constructor `tree`) and `live` (constructors `otsKey` and `chain`). `Bonsai.path_evaluated` holds in both key modes and replaces `path_evaluated_of_built`; `ROM.fhtCollision_of_collisionWin` and `ROM.prEvent_collisionWin_le` hold for every mode. `ROM.Pending.regularCollision` is still a field of `ROM/Direct.lean` and is now a theorem.
- **Reason:** `ROM.CollisionWin` quantifies over the tables that agree with the final cache. `PathCall` named, at a leaf outside the built slice of a regular key, calls on nodes of the full tree, which no honest computation evaluates. Such a table is unconstrained at their points, so for a regular key `CollisionWin` held for every accepted signature at such a position, whether or not a query collided, and it was not an event of `ROM.prEvent_honestCollision_le`. The extraction already proved that its collisions are at built nodes; the events dropped that fact.
- **Plan file updated:** yes, [proof-direct.md](proof-direct.md#the-collision-classes-of-f-h-and-t), [milestones.md](milestones.md) and [roadblocks.md](roadblocks.md#mechanism).

## `HiddenChainQueried` names one-time keys on paths only

- **Date:** 2026-12-09.
- **Plan:** [proof-direct.md](proof-direct.md#the-hidden-input-events) and `ROM/HiddenQueries.lean` stated `ROM.HiddenChainQueried` for some one-time key `p : Position` in the built slice.
- **Implementation:** the event is stated for the one-time key `pathPos J ℓ` of some position `J` and layer `ℓ`, as the residual event `hiddenChainValue` has it. `ROM.HiddenChainBound` changes with it; `ROM.hiddenChainQueried_of_residualWin` and `ROM.residual_hiddenChainValue_le` are unchanged in statement.
- **Reason:** the statement `ROM.HiddenChainBound mode b` was false for every bound below 1 at about 4,200 queries. The honest values of the event are read under `ROM.tableOf`, the final cache extended with zeros. At a position on no path (a tree of layer 2 other than tree 0, or a tree number of layer 1 from $2^{16}$) no honest computation evaluates anything: the node that the key signs and the chain value at step 0 read as zero nodes, and the counter search reads the digit-hash answers of the queries of the adversary. An adversary that queries the digit hash of the zero node at that address for the counters 0, 1, … until one qualifies, and then queries F at step 0 of a chain with a positive digit on the zero node, shows the event with certainty.
- **Plan file updated:** yes, [proof-direct.md](proof-direct.md#the-hidden-input-events).

## The pending register holds hypotheses, not `sorry`

- **Date:** 2026-12-09.
- **Plan:** [roadblocks.md](roadblocks.md#mechanism): `Pending.lean` holds one theorem per open statement, each proven by `sorry`, and is the only file allowed to contain `sorry`. `ROM.Pending` had the field `regularCollision`.
- **Implementation:** `Pending.lean` defines `ROM.OpenStatements`, a structure with one field per open statement, and proves `ROM.bound_of_openStatements : Statements.Bound mode 2 0 η` from it, with the proven bounds of the digit-hash collision and the exhausted search filled in. No file contains `sorry`, and `ci_checks.py` checks every file. `ROM.Pending` has the single field `residual`.
- **Reason:** the build runs with `--wfail`, and a `sorry` is a warning. A theorem proven by `sorry` can be used by accident; a hypothesis cannot be dropped. The release check already rejects a theorem with a hypothesis. The collision classes of regular keys are proven.
- **Plan file updated:** yes, [roadblocks.md](roadblocks.md#mechanism), [proof-direct.md](proof-direct.md#the-assembly), [layout.md](layout.md) and [review-guide.md](review-guide.md#ci).

## One home for the lemmas about the specification

- **Date:** 2026-12-09.
- **Plan:** [layout.md](layout.md) listed `Bonsai/SpecLemmas.lean` and `Bonsai/Honest.lean` side by side.
- **Implementation:** the two files, with `Bonsai/L1_wotsC.lean` and `Bonsai/Sizes.lean`, each had their own copy of the lemmas about bits and digits, of the path of positions (`pathPos`, `SpecLemmas.pathPosition`, `Sizes.layerPosition`), of `isLive_iff`, of chain composition, of the tree functions and of the counter search. There is now one copy: `Bonsai/Bits.lean` and `Bonsai/Positions.lean` are new, in the namespace `Bonsai`; `SpecLemmas.lean` states its tree and chain lemmas with `Roadmap.L3.node`, `Bonsai.L3P.spine` and `Roadmap.L2.chain` and has no recursive definition of its own; `Honest.lean` imports `SpecLemmas.lean` and `Ots.lean`; `Ots.counterAt` and `Ots.chainsAt` are `Bonsai.sigLayer`.
- **Reason:** the files were written in parallel. A lemma proven twice under two names is found by half of its users.
- **Plan file updated:** yes, [layout.md](layout.md).

## The coverage bound of custody keys has the constant 17/8 and three lower-order terms

- **Date:** 2026-12-09.
- **Plan:** [proof-direct.md](proof-direct.md#statements-still-to-prove) expected $q \cdot 2^{-160}$ for FORS coverage, and [lemmas.md](lemmas.md#probability-lemmas-bonsai) stated PROB5 with the term $q^2/2^{513}$.
- **Implementation:** `ROM.coverageBound_custody` proves `ROM.CoverageBound .custody` with $q/2^{163} + (q/2^{160} + q/2^{320}) + q/2^{160} + q \cdot q_s/2^{512} + (q + q_s)^2/2^{513}$. The coverage itself costs $q/2^{163}$, with the sharp value of NUM2. The two terms $q/2^{160}$ are the query keyed by SK.prf and the guessed randomizer. The terms over $2^{512}$ and $2^{513}$ are a query to D at a first-stage digest that the signing oracle samples later, and a collision of the first stage among the at most $q + q_s$ points of I.
- **Reason:** the digests of the signing oracle are independent of the adversary only if the signing oracle samples them. That needs the randomizer point, the point of I and the point of D of each signing query to be sampled by the signing oracle, and each of the three has its own event. The collision term counts the points of I of the signing oracle too.
- **Plan file updated:** yes, [proof-coverage.md](proof-coverage.md#b3-in-lean-custody-keys), [proof-direct.md](proof-direct.md#statements-still-to-prove) and [lemmas.md](lemmas.md) (PROB5, B3).

## The coverage lemma is an expectation over the draws to come, without padding and without a tape

- **Date:** 2026-12-09.
- **Plan:** [proof-coverage.md](proof-coverage.md) and [lean-components.md](lean-components.md) planned the covered fraction of the final history as the potential of a query to D, padded to the budget with `coveredFraction_mono`, and named VCVio's `ClassIndexedTape.lean`.
- **Implementation:** `ROM.prEvent_coveredHit_le` uses the potential `ROM.covPot`: for each digest of the adversary, the probability that the history, extended to $n$ entries by independent draws, covers it. `ROM.expected_covPot_le` bounds its final expectation by induction on the computation with its query budget. Monotonicity is used once, at the end. The bound on the length of the history is part of the event.
- **Reason:** the covered fraction of the final history is not known when the adversary queries D, and the potential of a digest rises and falls as the history grows, so the form with increments on every outcome (`expected_credit_of_increments`) does not apply. A tape of answers drawn in advance would need the equivalence of the lazy oracle with owners and the tape oracle; the expectation over the draws to come needs none.
- **Plan file updated:** yes, [proof-coverage.md](proof-coverage.md#b3-in-lean-custody-keys), [proof-direct.md](proof-direct.md#generic-lemmas-by-kind-of-event) and item 5 of [lean-components.md](lean-components.md).

## The randomizer does not protect the digest point; regular keys need the randomizer search

- **Date:** 2026-12-09.
- **Plan:** [proof-coverage.md](proof-coverage.md) listed "a query to D whose input later becomes a signing input, which requires having guessed the randomizer", and treated regular keys as custody keys with PROB1 and PROB3 added.
- **Implementation:** for custody keys the guessed randomizer is charged at the point of I, where the message links the query of the adversary to one signing query ($q/2^{160}$), and a query to D at a later signing input is charged to the 512-bit first-stage digest ($q \cdot q_s/2^{512}$). `ROM.CoverageBound .regular` is not proven.
- **Reason:** a point of D holds the randomizer but not the message, so charging it to the randomizer pairs every query to D with every signing query: $q \cdot q_s/2^{160}$. For regular keys the signing oracle tries $2^{9}$ candidates on average, and charging every candidate gives $2^{9} \cdot q/2^{160}$; only the accepted candidate matters, and its bound needs the randomizer search as a sequential search (PROB1 in the random-oracle model).
- **Plan file updated:** yes, [proof-coverage.md](proof-coverage.md#regular-keys) and [roadblocks.md](roadblocks.md).

## The key-guess terms are counted in the constant c

- **Date:** 2026-12-09.
- **Plan:** [goals.md](goals.md#security-level) required $\eta \le 2^{-160}$ for all $q \le 2^{160}$ and listed guessing the 320-bit key K among the terms of $\eta$.
- **Implementation:** the key guesses are bounded by terms linear in $q$: $q/2^{320}$ for K, and $q/2^{160} + q/2^{320}$ for SK.seed and for SK.prf (`ROM.prEvent_keyQueried_le`, `ROM.prEvent_seedQueried_le`, `ROM.prEvent_prfQueried_le`). Each term $q/2^{320}$ is $2^{-160} \cdot q/2^{160}$ and is counted in $c$, adding $2^{-160}$ to it. $\eta$ keeps the terms $q \cdot q_s/2^{512}$ and $(q + q_s)^2/2^{513}$ of the stage I and the exhaustion term $2^{-1496310}$. NUM3 fixes the constants.
- **Reason:** a term $q/2^{320}$ equals $2^{-160}$ at $q = 2^{160}$, so with any other term $\eta$ exceeds $2^{-160}$ there. A term linear in $q$ has the form of the main term.
- **Plan file updated:** yes, [goals.md](goals.md#security-level).

## The hidden-input events share one term with the guess of SK.seed, in both key modes

- **Date:** 2026-12-09.
- **Plan:** [proof-direct.md](proof-direct.md#direct-finish) expected $q/2^{160}$ per class of hidden inputs, plus the losses of the hops for SK.seed and K, and [lemmas.md](lemmas.md) (R4) charges $2 \cdot 2^{-160}$ per query at a point with a hidden honest input. [roadblocks.md](roadblocks.md) planned an instance of VCVio's `CanonicalGraph`.
- **Implementation:** `ROM.prEvent_hiddenQueried_le` bounds the queries for hidden chain values and for unrevealed FORS secrets together by $q/2^{160} + q/2^{320} + 2^{-1496310}$, for both key modes. `ROM.hiddenChainBound` and `ROM.unrevealedQueryBound` state the two classes one by one. The label games (`ROM/LabelGames.lean`) are handlers of the owner-tagged queries; their cell operations are queries of the owner `post`, which issues no query in the experiment.
- **Reason:** a call of F has one address, so it guesses one value: the label of the parent of its address, or SK.seed. One potential over the query log charges it once. The hidden set depends on the digits and on the signing history, so the disclosure argument is an invariant of the run and not a statement about a fixed set of cells. The only failed signing query that reads unrevealed secrets is one with an exhausted one-time counter search, which is bounded in both key modes.
- **Plan file updated:** yes, [proof-direct.md](proof-direct.md#the-hidden-input-events), [roadblocks.md](roadblocks.md), [milestones.md](milestones.md) and [layout.md](layout.md).

## The coverage bound of regular keys charges only live prepared randomizers

- **Date:** 2026-12-09.
- **Plan:** [proof-coverage.md](proof-coverage.md) listed PROB1 and PROB3 as additions to the custody argument, and [lemmas.md](lemmas.md#probability-lemmas-bonsai) states PROB1 for an independent uniform sequence.
- **Implementation:** `ROM.coverageBound_regular` proves `ROM.CoverageBound .regular` with $\tfrac{45}{16} \cdot q/2^{160} + q/2^{320} + 3(q + 2^{32} q_s)^2/2^{513}$. The guessed randomizers cost $q/(2^{160} - (q + 2^{32}))$, which is at most $\tfrac{25}{16} \cdot q/2^{160}$ as long as the whole bound is below 1. PROB1 is not used as a statement about an independent sequence: `ROM.Coverage.prEvent_search_le` bounds the probability that the search of the signer ends in a given set of randomizers, from a state that the adversary prepared.
- **Reason:** the candidates of a search are not independent of the cache: the adversary may have queried some of them. Charging every candidate gives $2^{9} \cdot q/2^{160}$. A prepared randomizer matters only if its digest is live, which costs the adversary $2^{9}$ queries on average and cancels the $2^{9}$ candidates of the search. The factor above 1 comes from prepared randomizers with a digest that is not live: they make the search longer.
- **Plan file updated:** yes, [proof-coverage.md](proof-coverage.md#regular-keys), [proof-direct.md](proof-direct.md#statements-still-to-prove), [roadblocks.md](roadblocks.md), [milestones.md](milestones.md) and [layout.md](layout.md).

## The assembly bounds the two hidden-input events together

- **Date:** 2026-12-09.
- **Plan:** [proof-direct.md](proof-direct.md#the-assembly) and [roadblocks.md](roadblocks.md#mechanism) had one bound per kind of residual event (`ROM.Pending`), and `Pending.lean` derived the custody statement from separate bounds on the hidden chain values and the unrevealed FORS secrets.
- **Implementation:** `ROM.win_cases` splits a win into six events, with `ResidualWin .hiddenChainValue` or `UnrevealedWin` as one of them, bounded by `ROM.prEvent_hiddenWin_le`. `ROM.Pending`, `ROM.direct_bound`, `ROM.direct_bound_linear` and the parametric custody theorems are deleted.
- **Reason:** `UnrevealedWin` is a part of the kind `secretsHonest`, so a sum over the kinds cannot use the joint bound. The separate bounds sum to $2q/2^{160} + 2q/2^{320}$ and give $c = \tfrac{49}{8} + 3/2^{160}$ for custody keys, about 157.39 bits. The joint bound gives $c = \tfrac{41}{8} + 2/2^{160}$, about 157.64 bits.
- **Plan file updated:** yes, [proof-direct.md](proof-direct.md#the-assembly), [lemmas.md](lemmas.md#concrete-bounds), [goals.md](goals.md#security-level) and [milestones.md](milestones.md).

## `Pending.lean` is `ROM/Assembly.lean`

- **Date:** 2026-12-09.
- **Plan:** [layout.md](layout.md) and [roadblocks.md](roadblocks.md#mechanism) had a pending register `Pending.lean` with the open statements of the direct finish as hypotheses.
- **Implementation:** no statement of the direct finish is open in either key mode. `ROM.OpenStatements` is deleted, and the assembly is in `ROM/Assembly.lean`. The Lake globs, `ci_checks.py`, `Roadmap/Attr.lean` and the workflow no longer name `Pending`.
- **Reason:** without open statements the file is an ordinary module above the ROM line.
- **Plan file updated:** yes, [layout.md](layout.md), [roadblocks.md](roadblocks.md#mechanism) and [review-guide.md](review-guide.md#ci).

## A4 compares with the Lean specification on fixed inputs

- **Date:** 2026-12-09.
- **Plan:** [address-uniqueness.md](address-uniqueness.md) compared the A2 log with the log of `Surface/Spec/Trace.lean`, and before that with the Python implementation, with proptest or cargo-fuzz over (seed, message).
- **Implementation:** the tests of `src/uniqueness/differential.rs` compare with the executable `tracedump` only, on fixed inputs: a regular key with six messages, the eight regular edge positions of A3, and a custody key with one message and three positions with bit 31 at its edges. The Python implementation has no log, and the crate has no proptest or cargo-fuzz dependency.
- **Reason:** the Lean specification is the reference; a Python log would compare the signer with a second implementation of it. The edge positions are where shift and mask bugs appear, which random seeds rarely reach, and a regular signature costs the dump about 1 s, so the inputs are chosen rather than sampled. A3 adds no dependency to the crate, and neither does A4.
- **Plan file updated:** yes, [address-uniqueness.md](address-uniqueness.md).

## A4 compares the hypertree parents as a multiset and accounts for the top tree

- **Date:** 2026-12-09.
- **Plan:** [address-uniqueness.md](address-uniqueness.md) compared the two logs call by call.
- **Implementation:** every call is compared in order except H at address type 2, which is compared as a multiset per operation. Each signature of the specification ends with the calls of key generation's top tree, which must equal those of key generation in order.
- **Reason:** Rust builds each hypertree tree level by level and the specification's `subtree` recursively, so the parents come in another order. Rust keeps the top tree from key generation, and the specification's `xmssSign` rebuilds it in every signature. Both are differences of order and of recomputation, not of the points evaluated.
- **Plan file updated:** yes, [address-uniqueness.md](address-uniqueness.md#the-comparison-of-a4).

## The dump adds a signer at a chosen position and a streaming log

- **Date:** 2026-12-09.
- **Plan:** [address-uniqueness.md](address-uniqueness.md) took the Lean log from `Surface/Spec/Trace.lean`, which has only `verifyTrace`.
- **Implementation:** `fv/TraceDump.lean` runs `keyGen` and `sign` under `Hashes.logging` of `Surface/Spec/Trace.lean`. It defines two helpers of its own: `signAt`, the body of `signDetail` after the randomizer search, for the forced positions of A3, and `emitting`, which writes each call as it happens and replaces `Hashes.logging` with `--stream`. `Surface/` is unchanged.
- **Reason:** a message search reaches a given position, such as 0 or $2^{32} - 1$, only after about $2^{32}$ digests, and the Rust tests sign there through the test-only `sign_digest`. A custody top tree is about 28 million calls, too many for the log in memory. Files in `Surface/` need a review, and the helpers serve only the test.
- **Plan file updated:** yes, [address-uniqueness.md](address-uniqueness.md#the-comparison-of-a4) and [layout.md](layout.md).

## The pilot module and four placeholder modules are deleted

- **Date:** 2026-12-09.
- **Plan:** [layout.md](layout.md) listed `ROM/Pilot.lean`, and the header-only modules `ROM/R.lean` (R1 to R5), `ROM/Coverage.lean` (B3), `ROM/B3.lean` and `Roadmap/Hops.lean` (the hops G−1 to G4).
- **Implementation:** the five files are deleted. `ROM.nodeTag` and `ROM.prEvent_nodeTag_le` (the former `prEvent_nodeTag_le'`, with no hypothesis on the point) are in `ROM/Collisions.lean`; `ROM.Sibling.hTweak` is in `ROM/Sibling.lean`. The header-only modules of the compositional finish (`Roadmap/{T1,T2,T6,T8,L6,L7}.lean`, `Bonsai/T6B.lean`, `ROM/{B1,B2,B4,B5,T7B}.lean`), of the research target (`ROM/SharedBudget.lean`) and of the stretch goal (`ROM/B6C.lean`) stay: [milestones.md](milestones.md) plans them.
- **Reason:** the joint bound `ROM.prEvent_collisionWin_le` contains the class of the pilot, and no module used its event. The content that the four placeholders named is proven elsewhere: R1 in `Bonsai/Enc.lean`, R2 in the key hops and `ROM/HiddenBound.lean`, R5 in `Bonsai/Classify.lean` and `ROM/CollisionBound.lean` (R3 and R4 belong to the research target, whose module is `ROM/SharedBudget.lean`), B3 in `ROM/CoverageBound.lean` and `ROM/CoverageRegularBound.lean`, and the hops in `ROM/KeyHops.lean` and the events of `ROM/Assembly.lean`. A placeholder beside the proof sends a reader to an empty file.
- **Plan file updated:** yes, [layout.md](layout.md), [review-guide.md](review-guide.md#node-map), [proof-direct.md](proof-direct.md#organization-in-lean) and [milestones.md](milestones.md).

## One predicate for the calls that a logged run evaluates

- **Date:** 2026-12-09.
- **Plan:** [proof-direct.md](proof-direct.md#organization-in-lean) names `Bonsai/HonestTrace.lean` and `Bonsai/ForgedTrace.lean` for the two statements "honest calls are evaluated" and "forged calls are evaluated".
- **Implementation:** `Bonsai/Logged.lean` holds the two predicates on a computation over the logging hashes, with their rules: `Bonsai.Runs x a P` (from every log, `x` returns `a` and appends evaluations that include the calls of `P`) and `Bonsai.Logs P x Q` (every evaluation satisfies `P`). `HonestTrace.Runs` and `ForgedTrace.Logs` were the first predicate twice, with two sets of rules and of lemmas for the roles and for a chain; `Bonsai.Classify.Logs` was the second. A lemma about a function `f` of the specification is `runs_f` or `logs_f`. `trace` and `Evaluated` moved from `Bonsai/Calls.lean`, and the two unfolding equations of `chain` that `ForgedTrace` held are `SpecLemmas.chain_succ_right` and `SpecLemmas.chain_eq_pure`.
- **Reason:** the two files were written in parallel. `ForgedTrace.Logs` and `Classify.Logs` shared a name and bound the trace from opposite sides.
- **Plan file updated:** yes, [layout.md](layout.md).

## Naturality of the specification is above the ROM line

- **Date:** 2026-12-09.
- **Plan:** [layout.md](layout.md) placed the naturality of the specification in `ROM/Bridge.lean`.
- **Implementation:** `Bonsai/Natural.lean` holds `Hashes.map`, the lemmas `map_fn`, the tactic `natural`, the structure `Bonsai.Natural` and the lemmas `natural_fn` for the functions of the specification. `ROM/Bridge.lean` keeps the consequences for oracle handlers, tables and caches (`Natural.simulateQ_oracle`, `Natural.ofTable_of_ofCache`, `Natural.trace_of_ofCache`). The lemmas `fn_natural` of `ROM/Exhaustion.lean`, `ROM/Digit.lean` and `ROM/Sibling.lean` are `natural_fn` and are in `Bonsai/Natural.lean`. For a computation that a proof file defines, `map_fn` and `natural_fn` follow the definition: `structureAt` and `structureOn` in `Bonsai/Calls.lean`, `honestStructure` in `ROM/CollisionBound.lean`, `keyGenTail` in `ROM/KeyHops.lean`. `ROM/CellsNatural.lean` is `Bonsai/CellsNatural.lean`.
- **Reason:** a monad morphism relates any two monads, so naturality needs no oracle. With it above the ROM line, a statement about the logged run of a natural computation is stated for a hash family `H : Hashes Id` in `Bonsai/`, and not for the table of a cache in `ROM/`. The lemmas had two naming schemes in four files.
- **Plan file updated:** yes, [layout.md](layout.md) and [proof-direct.md](proof-direct.md#organization-in-lean).

## The classifications of digit-hash and message-dependent evaluations are stated over `Hashes`

- **Date:** 2026-12-09.
- **Plan:** [proof-direct.md](proof-direct.md#organization-in-lean) lists the deterministic statements in `Bonsai/`. `ROM/Digit.lean` and `ROM/CoverageCalls.lean` held two more, stated for the table of a cache: which digit-hash calls, and which randomizer, I and D calls, the honest computations evaluate.
- **Implementation:** `Bonsai/DigitCalls.lean` (`Bonsai.Digit.AgreeOffG`, the lemmas `fn_congr`, `DigitOk`, `digitOk_structureOn`, `digitOk_sign`, `not_digit_keyGen`) and `Bonsai/MsgCalls.lean` (`Bonsai.Coverage.AgreeOffMsg`, `MsgOk`, `msg_sign`, `msg_sign_custody`, `not_msg_keyGen`, `not_msg_structureOn`, `sign_custody_R`) state them for an arbitrary `H : Hashes Id`. Both used a handler `quietImpl` that logs all points but those of one kind, with a lemma `logs_of_congr` proven twice by induction on the oracle computation. `Bonsai/Quiet.lean` proves it once, for a predicate on points and with no oracle: `Bonsai.quietLogging skip H` is the logging family that skips the points with `skip`, and `Bonsai.Natural.logs_of_congr` follows from naturality along two monad morphisms out of the monad of computations that keep a condition on the log. `ROM/CoverageCalls.lean` keeps the statements about caches (`sign_cached`).
- **Reason:** neither statement mentions an oracle or a probability. The run uses them at `Hashes.ofTable f`.
- **Plan file updated:** yes, [layout.md](layout.md) and [proof-coverage.md](proof-coverage.md#b3-in-lean-custody-keys).

## Signer refinement: one extraction for the verifier and the signer

- **Date:** 2026-12-09.
- **Plan:** [rust-refinement.md](rust-refinement.md) described the Lean model of the verifier, extracted with no feature from the root `verify::verify`, and left the form of the signer's extraction open.
- **Implementation:** `extract.sh` runs Charon once with the `sign` feature and five roots: `verify::verify`, `wots::smallest_counter`, `sign::fors_sign`, `sign::wots_sign` and `sign::tree`. `Extracted/Funs.lean` and `Types.lean` hold the verifier and the signer. Every declaration of the verifier's model is unchanged up to its `Source:` line.
- **Reason:** the signer calls the verifier's functions of `src/hash.rs`, `fors::compress_roots` and `wots::compress_endpoints`. Two extractions would give two Lean types for `Position` and `Hashes`, and no lemma of the verifier proof would apply to the signer. Charon accepts only free functions as roots, so `fors_sign`, `wots_sign` and `tree` are free functions of `src/sign.rs`.
- **Plan file updated:** yes, [rust-refinement.md](rust-refinement.md), [layout.md](layout.md) and [`fv/Refinement/README.md`](../Refinement/README.md#regenerating-extracted).

## Signer refinement: the BLAKE2 boundary holds a prefix state and a keyed hash

- **Date:** 2026-12-09.
- **Plan:** [rust-refinement.md](rust-refinement.md) listed five boundary functions, all on the verifier's path, and left the cached digit-hash prefix and the keyed BLAKE2b of the signer outside the boundary.
- **Implementation:** `src/primitive.rs` has `Prefixed::{new, finish}` and `keyed_blake2b_512` under the `sign` feature. `Extracted/TypesExternal.lean` and `FunsExternal.lean` define `Prefixed` as the bytes of the prefix, `finish` as BLAKE2s-256 of the prefix followed by the suffix, and `keyed_blake2b_512` as BLAKE2b-512 with the key over the seed followed by the parts.
- **Reason:** the counter search hashes one 82-byte prefix with every counter, and compressing its first block once is a performance requirement. A derived sibling is the one keyed hash of `sign::tree`.
- **Plan file updated:** yes, [rust-refinement.md](rust-refinement.md) and [`fv/Refinement/README.md`](../Refinement/README.md#the-blake2-boundary).

## Signer refinement: changes to the signer's source

- **Date:** 2026-12-09.
- **Plan:** [rust-refinement.md](rust-refinement.md) called the counter-search and node-computation functions small and fixed-size, and named no change to `src/sign.rs`.
- **Implementation:** the extracted functions follow the [source constraints](../Refinement/README.md#source-constraints). The loop over counters is `wots::first_counter` with the rule as a closure, and the honest signer calls `wots::smallest_counter`. `wots::count_ones` has the steps of `u32::count_ones`, and `DIGIT_BIT_MASKS` is written out and compared with `digit_bit_masks` in a constant assertion. Secrets are written into slots of the caller, in place of `Zeroizing` temporaries. `sign::tree` and `sign_found` are generic in the clock `trace::Laps`. Signatures and `vectors/` are byte-identical, and signing time is unchanged.
- **Reason:** Aeneas has no model of `u32::count_ones`, of `zeroize` or of `dyn` clocks, and a `const fn` loop gives a Lean constant that does not reduce.
- **Plan file updated:** yes, [rust-refinement.md](rust-refinement.md) and [open-items.md](open-items.md).

## Signer refinement: three statements, with the signed node per function

- **Date:** 2026-12-09.
- **Plan:** [rust-refinement.md](rust-refinement.md) put `sum_of_digits` equal to the digit sum in step 3, and stated step 2 as lemmas without release statements.
- **Implementation:** `Refinement/Refinement/SignerStatement.lean` states `CounterRefines`, `DigitSumRefines` and `SignedNodeRefines`, and `Audit.lean` checks `counter_refines`, `digit_sum_refines` and `signed_node_refines` as it checks `verify_refines`. `SignedNodeRefines` is about `sign::fors_sign` and `sign::tree`, the two functions that return the node. It has two premises: the hashes of the key are `Hashes::new` of its public seed, and the FORS indices of the digest are below 1024. The proofs import `Bonsai.SpecLemmas` and `Bonsai.Ots`.
- **Reason:** the digit sum is part of the counter search, so it belongs to step 2. `sign_found`, which passes the node to the counter search, does not translate yet, so the statement stops at the functions that compute the node. `SigningKey::build` establishes the first premise and `hash::message_digest` the second.
- **Plan file updated:** yes, [rust-refinement.md](rust-refinement.md), [milestones.md](milestones.md), [roadblocks.md](roadblocks.md), [layout.md](layout.md) and [review-guide.md](review-guide.md#ci).

## Leakage: the trace is the log of the hash calls

- **Date:** 2026-12-09.
- **Plan:** [side-channels.md](side-channels.md) ran the specification in a trace monad that records hash calls, branch decisions and memory indices.
- **Implementation:** `Bonsai/Leakage.lean` takes the log of `Hashes.logging`, the trace that the extraction proofs use, and observes each evaluated point through the decoder of the public seed: role, address, primitive, input length and counter. Addresses stand for the memory indices. Branch decisions are not recorded separately. Each branch of `sign` but one decides which call follows; the exception is the selection of the siblings of an authentication path in `subtree`, whose selectors `selectors_sign` shows to be fields of the public shape. The inventory of branches is a table in the plan file, read from the code.
- **Reason:** the specification is generic only in the monad of the hashes, and `Surface/` is not changed for a proof. A monad that records branches needs a second definition of every function of `Surface/Spec/Sign.lean`, with a proof that it agrees with the first.
- **Plan file updated:** yes, [side-channels.md](side-channels.md).

## Leakage: the trace depends on more than the signature and the count

- **Date:** 2026-12-09.
- **Plan:** [side-channels.md](side-channels.md) said that the trace of `sign` depends only on the signature and the number of rejected randomizer candidates.
- **Implementation:** `observation_sign` gives the trace as `leak H mode pk M σ r`. Besides the signature and the count $r$, it takes the key mode (a custody key builds full trees), the public key and the message (the digest gives J and the FORS indices, and the length of the message is the input length of the randomizer and of I), and the hash family: the number of steps of each chain is a digit of the digit hash, which the signature does not contain and `leak` recomputes as the verifier does. All of these are public. With them fixed, the trace is a function of $r$ alone, and $r = 0$ for a custody key.
- **Reason:** the claim of the plan holds when "depends on the signature" means "is computable from the public key, the message and the signature with the public hash, for a known key mode". As a function of the signature and the count alone it fails for a statement over all hash families: the first call has `44 + |M|` input bytes (`leak_head`), and under a hash family that ignores its inputs a custody key signs two messages of different lengths with the same signature and the same count (`observation_sign_depends_on_message`).
- **Plan file updated:** yes, [side-channels.md](side-channels.md).

## Leakage: PROB1 is about the accepted digest

- **Date:** 2026-12-09.
- **Plan:** [side-channels.md](side-channels.md) said that PROB1 shows that in the random-oracle experiment the rejection count is independent of the accepted randomizer.
- **Implementation:** `ROM/LeakageCount.lean` proves that the accepted digest is independent of the pair of the count and the accepted randomizer, and uniform on the live digests, on the event that the search accepts at a randomizer at which the state of the oracle caches no live digest (`prEvent_search_digest`), from every state. From a state without live digests there is no exception (`prEvent_findRandomizer_count_fresh`). The independence of the count and the accepted randomizer is not proven.
- **Reason:** the digest is what the signature reveals beyond the randomizer: the position J and the FORS indices are bits of it. The exception is needed: at a randomizer with a prepared live digest the search accepts a digest that the adversary knows. The count and the randomizer are not independent from every state: with a live digest prepared at one randomizer, the ratio of the joint probabilities at that randomizer and at a fresh one depends on the count.
- **Plan file updated:** yes, [side-channels.md](side-channels.md) and [lemmas.md](lemmas.md).

## Signer refinement: the signature is written at offsets, from one root

- **Date:** 2026-12-09.
- **Plan:** [rust-refinement.md](rust-refinement.md) named `sign_found` and `sign_choosing` as the functions of step 3, and the extraction had the roots `wots::smallest_counter`, `sign::fors_sign`, `sign::wots_sign` and `sign::tree`.
- **Implementation:** the roots are `verify::verify` and `sign::sign_honest`. `sign_honest`, `sign_message` and `sign_found` are free functions that write into a `[u8; SIGNATURE_BYTES]` at offsets; `SigningKey::sign` runs `sign_honest` on a wiped heap buffer (`sign_buffered`). The counter rule is the trait `CounterRule` with `Honest` and, in test builds, `Bent`. `write_path` writes a path from the levels of a tree. The randomizer search continues `primitive::KeyedPrefix`, a third addition to the BLAKE2 boundary. `PRUNED_POSITION_BITS` is written out. The helpers `append` and `field` are removed with the test of `append`.
- **Reason:** Aeneas has no model of a cursor advanced with `split_off_mut` or of `Zeroizing<Vec<u8>>`, rejects a function item passed as `impl Fn`, and reads a parameter named `trace` as the module `trace`. One root gives the whole signer in one model. Signatures and `vectors/` are byte-identical, and signing time is unchanged.
- **Plan file updated:** yes, [rust-refinement.md](rust-refinement.md), [milestones.md](milestones.md), [roadblocks.md](roadblocks.md), [layout.md](layout.md) and [`fv/Refinement/README.md`](../Refinement/README.md#the-full-signer).

## Signer refinement: the target of step 3 is stated before its proof

- **Date:** 2026-12-09.
- **Plan:** [rust-refinement.md](rust-refinement.md) stated the full signer as "Rust returns σ if and only if the specification returns `some σ`", with no Lean statement.
- **Implementation:** `Refinement/Refinement/SignerStatement.lean` has `SignRefines` and the invariant `KeyBuilt`, with no theorem of that type. The signature is compared through `Signature.decode` of the bytes that `sign_honest` writes, and a panic of the Rust signer is a failed assertion of the model. The lemmas for the parts of a signature are proven; the composition in `sign_found` is not.
- **Reason:** the statement fixes what the remaining proof must show, as `VerifyRefines` did for the verifier. `Signature.decode` reads every field at its offset, which is the form of the lemmas about the bytes.
- **Plan file updated:** yes, [rust-refinement.md](rust-refinement.md) and [milestones.md](milestones.md).

## The custody coverage lemma is a case of the lemma with a kept history

- **Date:** 2026-12-09.
- **Plan:** [proof-coverage.md](proof-coverage.md#b3-in-lean-custody-keys) had two generic lemmas with two potentials: `ROM.prEvent_coveredHit_le` (`ROM/CoverageLemma.lean`, potential `covPot`) for custody keys and `ROM.prEvent_keptHit_le` (`ROM/CoverageRegularLemma.lean`, potential `keptPot`) for regular keys, and two comparisons of the ideal average with NUM2.
- **Implementation:** `ROM/CoverageLemma.lean` proves `ROM.prEvent_keptHit_le` once, and `ROM.prEvent_coveredHit_le` is its case `keep := fun _ => true` with one law. `ROM.avgCov draw covered` is `ROM.avgCov₂ draw draw covered`. `ROM/CoverageIdeal.lean` proves `ROM.Coverage.avgCov₂_le_of_live` once, and `avgCov_digestDraw_le` is its case with every position live. `ROM/CoverageRegularLemma.lean`, `covPot`, `covRate`, `expected_covPot_le`, `avgCov_le_of_uniform` and `avgCov_eq_of_uniform` are deleted.
- **Reason:** the two proofs were the same induction. A history that keeps every tag is a kept history, and a history uniform on all positions is uniform on the image of the identity embedding.
- **Plan file updated:** yes, [proof-coverage.md](proof-coverage.md#b3-in-lean-custody-keys), [proof-direct.md](proof-direct.md#generic-lemmas-by-kind-of-event), [lean-components.md](lean-components.md), [milestones.md](milestones.md) and [layout.md](layout.md).

## The run of the direct finish has one module and one decomposition

- **Date:** 2026-12-09.
- **Plan:** [proof-direct.md](proof-direct.md#organization-in-lean) had the run `ROM.directRun` in `ROM/Direct.lean` and `ROM.honestStructure` in `ROM/CollisionBound.lean`. Each event bound read the stages of the experiment off its definition: `Digit.directPrefix_facts`, `Coverage.run_facts`, `Coverage.regInv_prefix` and `ROM.honest_point_mem_trace`.
- **Implementation:** `ROM/DirectRun.lean` defines `directPre`, `directExp`, `directBody`, `directRun`, `directPrefix` and `directSuffix`, and proves the facts about the run: `PrefixFacts` with `directPrefix_facts` for the state at the end of the phase before the adversary, `directSuffix_run` for the rest, and from these `exists_cache_of_pre`, `honest_point_mem_trace`, `honest_owner_of_evaluated`, `cached_of_verify_evaluated`, `verifySignature_of_wins`, `logged_after_prefix`, `prEvent_directRun_targetHit_le` and `prEvent_directRun_le_of_body`. `ROM/Direct.lean` keeps `ResidualWin` and the extraction theorem. The theorems of `ROM/CollisionBound.lean` are stated on `directRun mode A`, which is the experiment they had written out. `ROM.exists_cache_after_pre` and `ROM.exists_cache_of_natural_pre` are deleted.
- **Reason:** the phase before the adversary was written out at 26 places, and four proofs destructured the same experiment. A change to the experiment now touches two lemmas.
- **Plan file updated:** yes, [proof-direct.md](proof-direct.md#the-run-of-the-direct-finish) and [layout.md](layout.md).

## `HonestCall` names the tree nodes that the key builds

- **Date:** 2026-12-09.
- **Plan:** [proof-direct.md](proof-direct.md#the-collision-classes-of-f-h-and-t) used `Bonsai.HonestCall` for R5 with the tree nodes of the full tree, and `Bonsai/SiblingCalls.lean` traversed key generation, the honest structure and signing a second time to prove `Bonsai.OffSibling`.
- **Implementation:** the constructor `HonestCall.treeNode` bounds the index by the built height: a node of the built slice, or the leftmost node above it. `Bonsai.Classified.offSibling` derives `OffSibling` from `Classified` for one evaluation, and `offSibling_keyGen`, `offSibling_structureOn` and `offSibling_sign` follow from the classification. The statements of `HonestCall.eq_of_tweak_eq`, of the `classified_` theorems and of `ROM.honestUnique_instrumented` are unchanged; the proof of `eq_of_tweak_eq` takes the bound $i < 2^{16}$ from `builtHeight_le`.
- **Reason:** `Classify.logs_xmssTree` already proved the narrower bound at both uses of the constructor and then weakened it. With the bound kept, an honest call of H at the address of a derived sibling is excluded by inversion.
- **Plan file updated:** yes, [proof-direct.md](proof-direct.md#the-collision-classes-of-f-h-and-t) and [layout.md](layout.md).

## `bound_of_coverage` states an inequality on the advantage

- **Date:** 2026-12-09.
- **Plan:** [proof-direct.md](proof-direct.md#the-assembly) had `ROM.bound_of_coverage` (DIRECT) with the conclusion `Statements.Bound mode 3 0 η`, where `η` held the terms $q/2^{320}$ and the bound of the derived sibling.
- **Implementation:** `ROM.bound_of_coverage` concludes $\mathrm{Adv} \le 3 \cdot q/2^{160} + q/2^{320} + 2/2^{1496310} + \texttt{siblingBound} + \texttt{bCover}$ from `SignerHyp` and `Adversary.QueryBound`. `ROM.custodyBound` and `ROM.regularBound` are unchanged.
- **Reason:** `Statements.Bound` holds for every scheme with a large `η`, and a term linear in $q$ inside `η` is the shape that `Surface/Statements.lean` warns against. The intermediate theorem needs no constant.
- **Plan file updated:** no change needed: [proof-direct.md](proof-direct.md#the-assembly) describes the theorem as the sum of the event bounds.

## The decoder of calls of F, the names of cells and the hidden cells are above the ROM line

- **Date:** 2026-12-09.
- **Plan:** [proof-direct.md](proof-direct.md#the-hidden-input-events) had `ROM.par`, `ROM.chainCell` and `ROM.fCall` in `ROM/Labels.lean`, `ROM.secretCall` in `ROM/KeyClasses.lean`, `ROM.cellOf` in `ROM/Deferred.lean`, `ROM.IsCellPoint` in `ROM/LabelGames.lean` and the predicates `HidChain`, `HidFors`, `Settled` and `Allowed` in `ROM/Disclosure.lean`, stated for the table of a cache.
- **Implementation:** `Bonsai/FCalls.lean` has one decoder, `Bonsai.cellOf`; `secretCall` is its restriction to the addresses of secrets, `IsCellPoint` is decided by it, and `fCall` is deleted. `Bonsai/CellNames.lean` holds `par` and `chainCell`, and `Bonsai/HiddenCells.lean` the four predicates, for an arbitrary `H : Hashes Id`; the run uses them at `Hashes.ofTable f`. `sim_of_off40` is in `Bonsai/Sim.lean`. The arithmetic of the coverage bound of regular keys is in `Numerics/Num3.lean`, and the lemmas about `ProbComp` that mention no handler are in `ROM/ProbLemmas.lean`.
- **Reason:** none of these mentions an oracle or a probability. Four functions decoded a point as a call of F, with four sets of lemmas.
- **Plan file updated:** yes, [proof-direct.md](proof-direct.md#the-hidden-input-events), [milestones.md](milestones.md) and [layout.md](layout.md).

## `Logs` takes any entry type, and the public roles have one congruence

- **Date:** 2026-12-09.
- **Plan:** [layout.md](layout.md) had `Bonsai.Logs` for the evaluations of the logging hashes and a separate predicate `Bonsai.Follows` for the reads of cells, and two congruence towers `Bonsai.Sim` and `Bonsai.PubSim` with eight lemmas proven in both.
- **Implementation:** `Bonsai.Logs` takes the type of the log entries as an implicit argument, and `Follows P x y` is `Logs P x (· = y.run)` at the entry type `CellRead`. `Bonsai.RoleSim H H' S` states the agreement on the roles G, H, T, I and D and holds the eight lemmas; `Sim` and `PubSim` extend it.
- **Reason:** in both cases the second copy was the first at another type or with more fields.
- **Plan file updated:** yes, [layout.md](layout.md).

## Signer refinement: step 3 is proven for the function that writes the signature

- **Date:** 2026-12-09.
- **Plan:** [rust-refinement.md](rust-refinement.md) stated step 3 of RB-SIGN for `SigningKey::sign`, and had `Refinement.SignRefines` as a target with no proof.
- **Implementation:** `Refinement.sign_refines : Refinement.SignRefines` (`Refinement/Refinement/Sign.lean`, with `SignLayers.lean`) is about `sign::sign_honest`, which writes the signature that `SigningKey::sign` returns, for every key that satisfies `KeyBuilt`. The bytes are compared through `Signature.decode`. A panic of the Rust signer is a failed assertion of the model, and the proof states both outcomes of `sign_found` with one predicate, `ReturnsOrAsserts`. The statements `SignRefines` and `KeyBuilt` are unchanged. `SigningKey::sign` passes the key and a zeroed buffer to `sign_honest` and returns the buffer; that call is read from the source.
- **Reason:** `SigningKey::sign` holds the buffer and the slot for secrets in `Zeroizing`, which Aeneas does not translate, and is a method, which Charon does not take as a root. The lemmas of the Aeneas library are about models that return, and `sign_found` fails an assertion when a counter search is exhausted.
- **Plan file updated:** yes, [rust-refinement.md](rust-refinement.md), [milestones.md](milestones.md), [roadblocks.md](roadblocks.md), [layout.md](layout.md) and [`fv/Refinement/README.md`](../Refinement/README.md#the-full-signer).

## Signer refinement: `SigningKey::build` assembles the key through two extracted functions

- **Date:** 2026-12-09.
- **Plan:** [rust-refinement.md](rust-refinement.md) left the relation of `KeyBuilt` to `SigningKey::build` open, with the seed derivation and the threaded leaves as its two obstacles.
- **Implementation:** `SigningKey::build` calls two free functions of `src/sign.rs`: `with_seeds` makes the key from the mode, the two seeds and the public seed, and `prepare_top` builds the top tree, keeps its levels and writes its root to the public key. `extract.sh` takes both as roots. `Refinement.key_build_refines : Refinement.KeyBuildRefines` (`Refinement/Refinement/KeyBuild.lean`) states that the key they return satisfies `KeyBuilt`, and that it is the key of `Surface.Spec.Concrete.keyGen` if the seeds are those of `deriveSeeds`. `derive_secrets` is unchanged and outside the extraction, and so are the threads of the custody build with the `std` feature.
- **Reason:** the body of `build` held closures, the wiped input `SecretInput` and `Zeroizing`, none of which translate, around a tail that does. The split moves no secret: the seeds are wiped at the same point, before the top tree is built. Keys, signatures and `vectors/` are byte-identical, and the time of key setup is unchanged. A boundary function for the seed derivation needs BLAKE2b-512 with a 40-byte key that writes into a wiped slot, a change to how the secrets of key generation are held; it is not made.
- **Plan file updated:** yes, [rust-refinement.md](rust-refinement.md), [milestones.md](milestones.md), [roadblocks.md](roadblocks.md), [layout.md](layout.md) and [`fv/Refinement/README.md`](../Refinement/README.md#the-full-signer).

## Signer refinement: the bytes of the signer are the encoding of the signature

- **Date:** 2026-12-09.
- **Plan:** [rust-refinement.md](rust-refinement.md) compared the bytes of the Rust signer with the signature of the specification through `Signature.decode` (`Refinement.SignRefines`).
- **Implementation:** `Refinement.sign_encodes : Refinement.SignEncodes` (`Refinement/Refinement/Encode.lean`) states that the bytes are `Signature.encode` of that signature. `Refinement.encode_of_decode` proves that a byte string that decodes to a signature is the encoding of that signature. `SignRefines` is unchanged.
- **Reason:** `Signature.decode` reads every field at its offset, and the fields cover the 7,812 bytes, so the decoded form determines the bytes. The second statement names the bytes that `SigningKey::sign` returns.
- **Plan file updated:** yes, [rust-refinement.md](rust-refinement.md), [milestones.md](milestones.md), [roadblocks.md](roadblocks.md), [layout.md](layout.md), [review-guide.md](review-guide.md) and [`fv/Refinement/README.md`](../Refinement/README.md#the-full-signer).

## Shared budget: the events of the run share one budget, with $c = \tfrac{25}{8}$ and $c = \tfrac{59}{16}$

- **Date:** 2026-12-09.
- **Plan:** [proof-shared-budget.md](proof-shared-budget.md) stated the shared-budget finish as one bound on the union of all events, with R3 and R4 under one budget and the result $c = 2$. [milestones.md](milestones.md) had it as not started, and [layout.md](layout.md) had `ROM/SharedBudget.lean` as a header-only file.
- **Implementation:** the events that are bounded in the run of the direct finish itself share one budget. `ROM/JointPotential.lean` adds potentials (`ROM.Credit.or`). `ROM/SharedBudget.lean` designates one target per point and bounds the collisions of F, H and T, the digit-hash collision and the preimage of a derived sibling together by $q/2^{160}$, with the guessed randomizers of a custody key on the same budget. `ROM/SharedRegular.lean` bounds the target hits and the accepted randomizers of a regular key together by $q/(2^{160} - (q + 2^{32}))$. `ROM/SharedAssembly.lean` adds the hidden inputs, the query keyed by SK.prf and the covered digests. The release theorems `custody_release_shared` and `regular_release_shared` have $c = \tfrac{25}{8} + 2/2^{160}$ (about 158.36 bits) and $c = \tfrac{59}{16} + 2/2^{160}$ (about 158.12 bits); `custody_release` and `regular_release` are unchanged.
- **Reason:** the three classes that stay additive are not events of one experiment with a constant bound per query. The hidden inputs are bounded in the deferred label game and the query keyed by SK.prf in the oblivious run, and the rate of the covered digests depends on the signing history. A query to F costs $2 \cdot 2^{-160}$ in every accounting, so the constant above $2$ is $1$ for SK.prf and $\tfrac18$ (custody) or $\tfrac14$ (regular) for the covered digests, and $\tfrac{7}{16}$ more for regular keys from the denominator $2^{160} - (q + 2^{32})$.
- **Plan file updated:** yes, [proof-shared-budget.md](proof-shared-budget.md), [goals.md](goals.md), [milestones.md](milestones.md), [roadblocks.md](roadblocks.md), [lemmas.md](lemmas.md), [layout.md](layout.md), [review-guide.md](review-guide.md), [open-items.md](open-items.md) and [PLAN.md](../PLAN.md).

## Shared budget: the accounting gives 2 plus the excess of the covered fraction

- **Date:** 2026-12-09.
- **Plan:** [proof-shared-budget.md](proof-shared-budget.md) took, for queries to D, the coverage bound in expectation, and stated the result of the accounting as $c = 2$.
- **Implementation:** the plan states the result as $c = 2 + \mathbb{E}[(X - 2 \cdot 2^{-160})^+] \cdot 2^{160}$ for the covered fraction $X$ of the final history, which NUM2 bounds by $2 + \tfrac18$ for custody keys and $2 + \tfrac14$ for regular keys.
- **Reason:** the adversary sees the signing history before it chooses between queries to D and other queries. The rate of a query to D is a martingale in the history (`ROM.keptRate`), and the maximum of a constant and a martingale is a submartingale. The sum of the two rates is the bound that the mean of NUM2 supports; a smaller constant needs the excess of $X$ over the constant.
- **Plan file updated:** yes, [proof-shared-budget.md](proof-shared-budget.md) and [open-items.md](open-items.md).

## The generic-attack estimate bounds $c$ from below by 1.83

- **Date:** 2026-12-09.
- **Plan:** [proof-shared-budget.md](proof-shared-budget.md) estimated the cost of inverting a chain value and then finding one of 52 neighbouring digit vectors as about $2^{159.1}$, and concluded that $c < 2$ is out of reach for 20-byte nodes.
- **Implementation:** the plan compares the attack with a linear bound through $\sup_q \mathrm{Adv}(q) \cdot 2^{160}/q$. In the order of the estimate the attack gives $c \ge 1.22$. With the digit search first, over the up to $53 \cdot 52 = 2756$ neighbours of all pairs of chains, and the inversion of the chain that the hit names second, it gives $c \ge 1.83$. The floor $c = 2$ is that of a bound on the union of the events.
- **Reason:** the two steps must both succeed, so the advantage is quadratic for small $q$, and an expected cost of $2^{159.1}$ does not give $\mathrm{Adv}(q) \ge 2q/2^{160}$. The inversion has probability $2 \cdot 2^{-160}$ per query, and it is the last step only if the digit search is done before it.
- **Plan file updated:** yes, [proof-shared-budget.md](proof-shared-budget.md), [goals.md](goals.md) and [open-items.md](open-items.md).

## Shared budget: general forms of lemmas of the direct finish, in the new modules

- **Date:** 2026-12-09.
- **Plan:** [layout.md](layout.md) has one home for each generic lemma: `ROM/Target.lean`, `ROM/CoveragePairs.lean`, `ROM/ProbLemmas.lean`, `Bonsai/Enc.lean` and `Numerics/Num3.lean`.
- **Implementation:** the modules of the shared-budget finish hold general forms beside the lemmas of the direct finish, which are unchanged:
  - `ROM.credit_freshHit` is `ROM.freshBad_step` with the count restricted to a class of points, and `ROM.credit_pair` is `ROM.pairBad_step` as a `Credit`;
  - `ROM.Shared.siblingHit_of_residualWin` is `ROM.Sibling.targetHit_of_residualWin` with the address of the forged point stated;
  - `ROM.Coverage.prEvent_body_rest_le` is `ROM.Coverage.prEvent_body_events_le` without the guessed randomizers;
  - `ROM.Coverage.expected_guessCount_le` is `ROM.Coverage.expected_guessPot_le` with the count of the digest queries, and `ROM.Coverage.guessPot_record_le` is the case of `guessPot_step_le` at a point that is no digest point;
  - `ROM.Shared.blake2s_of_decode_G` and `ROM.Shared.Returns` are statements about `Bonsai.Enc.decode`, and `ROM.tsum_prEvent_le_bind` is a statement about `ProbComp`;
  - `ROM.shared_custody_linear_eq`, `ROM.shared_regular_linear_eq` and `ROM.div_le_mul_div_23` are arithmetic of the constants.
- **Reason:** the shared-budget finish is in new files and leaves the modules of the direct finish as they are. A later tidy can move the general forms to the homes above and derive the special ones from them.
- **Plan file updated:** yes, [layout.md](layout.md) lists the new modules.

## Shared budget: the query keyed by SK.prf is charged through the query log of a stopped run

- **Date:** 2026-12-09.
- **Plan:** [proof-shared-budget.md](proof-shared-budget.md) had the query keyed by SK.prf as an event that stays additive, with $c = \tfrac{25}{8}$ and $c = \tfrac{59}{16}$, and named two statements that would put it on the budget of the target hits: an exact one, with the potentials `ROM.credit_freshHit` and `ROM.credit_pair` stated for the oblivious handler `ROM.oblImpl` with a log of owners, and one with a second-order term, with $c$ about $2.52$ for custody keys.
- **Implementation:** the exact statement is proven by another technique. `ROM/Stopped.lean` stops a handler at a state predicate (`ROM.stopAt`). `ROM/SharedPrf.lean` stops the run at the first query keyed by K or by SK.prf, keeps the potentials under the random oracle (`ROM.Credit.stopAt`), and counts their charged samples as entries of the query log before the stopping query. `ROM/PrfCost.lean` moves the cost of the query log (`ROM.prfCost`), an observation of the log, to the oblivious run and bounds its expectation by $q$ times the rate (`ROM.tsum_prfCost_directRunL_le`). The headlines are `ROM.prEvent_targetWin_or_guess_or_prf_le` and `ROM.prEvent_targetWin_or_badAt_or_prf_le`, with no second-order term. `ROM/SharedPrfAssembly.lean` gives the release theorems `custody_release_shared_prf`, with $c = \tfrac{17}{8} + 2/2^{160}$ (about 158.91 bits), and `regular_release_shared_prf`, with $c = \tfrac{45}{16} + 2/2^{160}$ (about 158.51 bits). The five earlier release theorems are unchanged.
- **Reason:** the invariants that count the pairs of a guessed randomizer are invariants of the experiment, and they do not hold in the oblivious run after a query keyed by SK.prf. The cost of the query log is a function of the log, which the run and the oblivious run share until that query, and it is fixed from that query on.
- **Plan file updated:** yes, [proof-shared-budget.md](proof-shared-budget.md), [goals.md](goals.md), [milestones.md](milestones.md), [roadblocks.md](roadblocks.md), [lemmas.md](lemmas.md), [layout.md](layout.md), [review-guide.md](review-guide.md), [open-items.md](open-items.md), [proof-direct.md](proof-direct.md) and [PLAN.md](../PLAN.md).

## Shared budget, regular keys: a stopped adversary, and the constant $\tfrac{45}{16}$

- **Date:** 2026-12-09.
- **Plan:** [proof-shared-budget.md](proof-shared-budget.md) named credits for the oblivious handler as the way to put the query keyed by SK.prf on the shared budget, and bounded the first class of a regular key by $\tfrac{23}{16} \cdot q/2^{160}$, in the regime $59 q < 16 \cdot 2^{160}$ of the constant $\tfrac{59}{16}$.
- **Implementation:** the bound of the accepted randomizers (`ROM.Coverage.prEvent_badAt_le_tsum`) is applied to the stopped adversary `ROM.stopComp`, the adversary until its first query keyed by K or by SK.prf (`ROM.prEvent_advRunQ_and_not_stop_le`, `ROM.map_advRunQ_stopComp_evalDistEq`, `ROM.prEvent_suffixQ_badAt_and_not_stop_le`, `ROM.prEvent_suffixQ_regular_le`). The constant of `regular_release_shared_prf` is $\tfrac{45}{16} = \tfrac{25}{16} + 1 + \tfrac14$, with $\tfrac{25}{16}$ for the first class (`Numerics.Num3.guess_le`).
- **Reason:** the bound of the accepted randomizers is not a `ROM.Credit` of the handler, so `ROM.Credit.stopAt` does not apply to it; it holds for every computation in the place of the adversary. A linear bound with the constant $\tfrac{45}{16}$ is below 1 while $45 q < 16 \cdot 2^{160}$, a larger range of $q$ than $59 q < 16 \cdot 2^{160}$, and on that range $2^{160}/(2^{160} - (q + 2^{32}))$ is at most $\tfrac{25}{16}$ and can exceed $\tfrac{23}{16}$.
- **Plan file updated:** yes, [proof-shared-budget.md](proof-shared-budget.md), [goals.md](goals.md), [milestones.md](milestones.md), [roadblocks.md](roadblocks.md) and [lemmas.md](lemmas.md).

## The generic-attack estimate bounds $c$ from below by 1.93

- **Date:** 2026-12-09.
- **Plan:** [proof-shared-budget.md](proof-shared-budget.md) took the inversion to succeed with probability $1 - e^{-2 x_1}$, split the queries between the two steps in advance, counted $53 \cdot 52 = 2756$ targets of the digit search, and concluded $c \ge 1.83$, at most about 159.13 bits.
- **Implementation:** the plan states the inversion law $p_1(x_1) = 1 - (1 - x_1) e^{-x_1}$, an adaptive budget (the digit search until its first hit, then the inversion with the rest of the queries) and the number of targets $T(d)$ of a digit vector $d$. The estimate is $c \ge 1.93$, at most about 159.05 bits: about $1.925$ for a typical one-time key, with $T$ about 2045, and about $1.935$ for a one-time key with all digits between 1 and 6, with $T = 2756$. With the earlier law and a fixed split the figures $1.22$ and $1.83$ are correct.
- **Reason:** the hidden input is found by sampling without replacement, with probability exactly $x_1$, and is not one of two independent preimages. A forger that stops the digit search at its first hit has more queries left for the inversion than a fixed split gives. The count 2756 holds only for a digit vector without the digits 0 and 7, which has probability about $2^{-26.2}$ per accepted digit vector.
- **Plan file updated:** yes, [proof-shared-budget.md](proof-shared-budget.md), [goals.md](goals.md) and [open-items.md](open-items.md).

## Shared budget: each general form is in the module of its topic

- **Date:** 2026-12-09.
- **Plan:** [layout.md](layout.md) listed `Credit` and `Credit.or` under `ROM/JointPotential.lean`, and [proof-shared-budget.md](proof-shared-budget.md) cited the potentials as lemmas of that file and `ROM.Shared.blake2s_of_decode_G` for R1. The modules of the shared-budget finish held general forms beside the lemmas of the direct finish.
- **Implementation:** each general form is in the module of its topic, and the lemma of the direct finish is derived from it:
  - `ROM.Credit`, `ROM.Credit.prEvent_le` and `ROM.Credit.or` are in `ROM/Collision.lean`, `ROM.credit_freshHit` (with `ROM.freshClassCount`) is in `ROM/Target.lean`, and `ROM.credit_pair` and `ROM.not_pairHit_of_pairCount_eq_zero` are in `ROM/CoveragePairs.lean`. `ROM.prEvent_freshHit_le` and `ROM.prEvent_pairHit_le` are proven through the credits, and there is no `ROM.freshBad_step` or `ROM.pairBad_step`. `ROM/JointPotential.lean` holds `ROM.prEvent_freshHit_or_pairHit_le` only;
  - `ROM.Sibling.siblingHit_of_residualWin` (`ROM/Sibling.lean`) states the preimage of a derived sibling with its address, and `ROM.Sibling.targetHit_of_residualWin` is derived from it. There is no `ROM.Shared.siblingHit_of_residualWin`;
  - `ROM.Coverage.prEvent_body_rest_le` is in `ROM/CoverageBound.lean`, with the facts of a run of the body as `ROM.Coverage.body_facts`, and `ROM.Coverage.prEvent_body_events_le` is derived from it and the term of the guessed randomizers;
  - `ROM.Coverage.expected_guessCount_le`, `guessCount`, `otherDigests` and `guessPot_record_le` are in `ROM/CoverageRegularGuess.lean`. `expected_guessCount_le` has a budget of its own, and `expected_guessPot_le` is its instance;
  - `Bonsai.Enc.Returns`, `Bonsai.Enc.blake2s_of_decode_G` and `Bonsai.Enc.role_ne_G_of_decode` are in `Bonsai/Enc.lean`, and `ROM.tsum_prEvent_le_bind` is in `ROM/ProbLemmas.lean`;
  - `Numerics.Num3.shared_custody_linear_eq`, `shared_regular_linear_eq`, `fiftyNine_sixteenths`, `div_le_mul_div_23` and the general `div_le_mul_div_of_le` are in `Numerics/Num3.lean`;
  - `ROM.badAt_stage_of_final` (`ROM/SharedRegular.lean`) states the step that `ROM/SharedRegular.lean` and `ROM/SharedPrf.lean` share: the event at the end of the run is the event at the end of the adversary's stage.
- **Reason:** `ROM/SharedPrf.lean` uses the general forms under a stopped handler with a query log, and one statement for each lemma leaves one place to change. No headline statement changes.
- **Plan file updated:** yes, [proof-shared-budget.md](proof-shared-budget.md), [layout.md](layout.md), [lemmas.md](lemmas.md) and [milestones.md](milestones.md).

## Side channels: the constant-time check runs the unit-test build, with suppressions for branch outcomes

- **Date:** 2026-12-09.
- **Plan:** [side-channels.md](side-channels.md#implementation-level) said to run the signer under valgrind memcheck in CI with the secret key bytes marked undefined, and to check that the test of a rejected randomizer candidate and of a rejected digit hash reveals the outcome only.
- **Implementation:** the check is the module `src/ctgrind.rs` of the unit-test build, run by `tests/ctgrind/run.sh` with the release profile. It marks K and the derived seeds undefined. The values that LEAK makes public are marked defined by client requests from the hooks of the address log (`src/log.rs`), and the outcomes of the live test and the `qualifies` test by two suppressions of one source line each. The script checks that each suppression matched once per test, which is the check of the outcome only. Test builds deny unsafe code instead of forbidding it, so that the client requests can use `asm!`.
- **Reason:** the accepted randomizer and the qualifying digit hash become public inside `src/sign.rs` and `src/wots.rs`, which the extracted model depends on and which have no hooks outside test builds. The hooks of the address log reach the values; no hook reaches the branch on a rejected value, and a suppression at that branch declassifies its outcome and nothing else.
- **Plan file updated:** yes, [side-channels.md](side-channels.md#implementation-level) and [review-guide.md](review-guide.md#ci).

## Side channels: the dudect tests hold the public work fixed and are not in CI

- **Date:** 2026-12-09.
- **Plan:** [side-channels.md](side-channels.md#implementation-level) said to add dudect-style statistical tests.
- **Implementation:** `examples/dudect.rs` compares a fixed input with one other input whose numbers of rejected randomizer candidates and of digit hashes are within 16 and 96 of those of the fixed input, and tests the residuals of an affine fit of the time to these two counts. The second class is one input, not random inputs. CI does not run it.
- **Reason:** the time of a signature depends on these two counts, which LEAK makes public, and random inputs differ from a fixed one in them. With random inputs drawn from a pool of 16 matched ones, the input that runs half of the time is faster in the low percentiles than each pool input, and the cropped tests fail in both key modes; with one input on each side they pass. A run takes minutes and its outcome depends on the load of the machine.
- **Plan file updated:** yes, [side-channels.md](side-channels.md#the-dudect-tests) and [milestones.md](milestones.md).

## B6-C: the compression model is added beside the declaration

- **Date:** 2026-12-09.
- **Plan:** [stretch-b6.md](stretch-b6.md) said that B6-C changes `Surface/Oracle.lean` and the proofs below the ROM line, and that the four oracles are replaced by two ideal compression functions.
- **Implementation:** `Surface/Oracle.lean`, `Surface/Games.lean` and the release theorems are unchanged. The compression model is a new review-surface file, `Surface/Compression.lean`, with its own experiment (`Compression.experiment`), and B6-C is to be a transfer from that experiment to the experiment of `Surface/Games.lean` through a simulator. The counter of an ideal compression is the byte offset modulo $2^{2w}$, as `F` reads it.
- **Reason:** the release theorems are stated against the idealized B6 and stay valid; a transfer adds the losses without restating them.
- **Plan file updated:** yes, [stretch-b6.md](stretch-b6.md), [layout.md](layout.md) and [assumptions.md](assumptions.md).

## B6-C: `Surface/Compression.lean` is outside the Lake libraries

- **Date:** 2026-12-09.
- **Plan:** [layout.md](layout.md) builds every file under `Surface/` outside `Surface/Spec/` in the library `BonsaiProofs`.
- **Implementation:** the globs of `BonsaiProofs` in `lakefile.toml` list the `Surface/` files by name and do not list `Surface.Compression`, so Lake does not build it. `ROM/B6CBlake2.lean` and `ROM/B6CRoles.lean`, which import it, are checked with `lake env lean` and are not committed, since `lake build --wfail` would fail on them. `ROM/B6CBlocks.lean` and `ROM/B6CDigit.lean` do not import it and build.
- **Reason:** the change to `lakefile.toml` waited for the owner. It is made: `"Surface.Compression"` is in the globs of `BonsaiProofs`, the two files are committed, and `Audit.lean` imports them.
- **Plan file updated:** yes, [stretch-b6.md](stretch-b6.md) and [layout.md](layout.md).

## B6-C: the first blocks of G as a list

- **Date:** 2026-12-09.
- **Plan:** [stretch-b6.md](stretch-b6.md) describes $B_S$ as a set of $N_S$ blocks.
- **Implementation:** `ROM.B6C.digitBlocks S` is a list of $N_S$ blocks, counted with repetition, and the loss is stated for the chaining values of its distinct blocks (`prEvent_digitCollision_le`, over `(digitBlocks S).dedup.length` samples).
- **Reason:** membership in a `Finset` built by `Finset.image` unfolds, under `whnf`, to the deduplication of its $2^{48}$ elements; membership in a list does not.
- **Plan file updated:** yes, [stretch-b6.md](stretch-b6.md).

## Signer refinement: the threads of a custody build, through a statement about `fill_leaves`

- **Date:** 2026-12-10.
- **Plan:** [rust-refinement.md](rust-refinement.md) left the threads that fill the top tree of a custody key with the `std` feature outside the refinement, with the missing statement that the chunks hold the leaves of one call of `fill_leaves`.
- **Implementation:** `Refinement.leaf_chunks_refine : Refinement.LeafChunksRefine` (`Refinement/Refinement/LeafChunks.lean`) states it for the extracted `fill_leaves`, every chunk size and the offsets `i * size` of the threaded code: the call on chunk `i` of `chunks_mut(size)` returns, and the chunks together are the leaves of the call on all of them at offset 0. `chunksOf` in `SignerStatement.lean` is the split of `chunks_mut`. What is read from `src/sign.rs` is that each thread of `std::thread::scope` runs `fill_leaves(key, i * chunk_size, chunk)` on chunk `i` and that the scope returns once every thread has. The source is unchanged apart from a doc comment of `SigningKey::leaves`.
- **Reason:** Aeneas does not translate threads, and the threaded code is already one call of `fill_leaves` per chunk.
- **Plan file updated:** yes, [rust-refinement.md](rust-refinement.md), [milestones.md](milestones.md), [roadblocks.md](roadblocks.md), [layout.md](layout.md) and [`fv/Refinement/README.md`](../Refinement/README.md#the-full-signer).

## Signer refinement: key generation from the 40-byte secret is extracted

- **Date:** 2026-12-10.
- **Plan:** [rust-refinement.md](rust-refinement.md) kept `derive_secrets` outside the extraction, since it called `blake2` and `src/backend.rs` directly and held its tags and seeds in `Zeroizing`, and named the change it needs: a boundary function for BLAKE2b-512 with a 40-byte key that writes into a wiped slot.
- **Implementation:** the boundary `src/primitive.rs` has `keyed_blake2b_512_into`, BLAKE2b-512 under the 40-byte secret of a label and parts written into a slot of the caller, and `wipe`, a call of `zeroize` whose Lean definition is the zero array. `derive_secrets` writes both seeds into slots of the caller through a slot for the tag, and hashes `PUBLISHED_PARAMETER_BLOCK`, which a constant item keeps compared with the built `PARAMETER_BLOCK` in every build. The free function `key_gen` derives the seeds, wipes the secret and the tag, laps the clock, makes the key with `with_seeds`, wipes the seeds and builds the top tree with `prepare_top`; `extract.sh` takes it as the root in place of `with_seeds` and `prepare_top`, and keeps the `Drop` impl of `SigningKey` opaque. `SigningKey::build` keeps `SecretInput` and holds three `Zeroizing` slots, which wipe the input and the slots again when it returns or unwinds. `KeyedBlake2b` loses its test-only transcript; the derivation logs its calls through `log::keyed`, which also runs the ctgrind hook that marks the tag undefined. The ctgrind suppression of the randomizer test follows its source line. Keys, signatures and `vectors/` are byte-identical, and the times of key setup in both modes and of signing are unchanged.
- **Reason:** the wipes stay at the points where the input, the tags and the seeds were wiped before, and every one of them is still wiped on unwinding. A wipe inside an extracted function needs a boundary function, since `zeroize` does not translate. The derived seeds are no longer returned by value, which leaves no moved copy on the stack. A constant computed by a `const fn` with a loop does not reduce in Lean.
- **Plan file updated:** yes, [rust-refinement.md](rust-refinement.md), [milestones.md](milestones.md), [roadblocks.md](roadblocks.md), [layout.md](layout.md), [side-channels.md](side-channels.md) and [`fv/Refinement/README.md`](../Refinement/README.md#the-full-signer).

## Signer refinement: the signer from the secret to the signature bytes

- **Date:** 2026-12-10.
- **Plan:** [rust-refinement.md](rust-refinement.md) proved `KeyBuildRefines` with the seed derivation as a hypothesis, and `SignRefines` for every key that satisfies `KeyBuilt`.
- **Implementation:** `Refinement.key_gen_refines : Refinement.KeyGenRefines` states that `sign::key_gen` returns, for every mode, secret, public seed, number of workers and content of its slots, a key that satisfies `KeyBuilt`, is the key of `Surface.Spec.Concrete.keyGen` and holds the encoding of its public key, and that the secret and the slots it returns are zero bytes. `Refinement.signer_refines : Refinement.SignerRefines` composes it with `sign_encodes` and `sign_refines`: `sign_honest` on that key writes `Signature.encode` of the specification's signature, or fails an assertion when the specification returns `none`. Both are in `Refinement/Refinement/KeyGen.lean`, and `Audit.lean` registers them with the same gate. The earlier statements are unchanged. Read from the source: `SigningKey::build` and `SigningKey::sign` call `key_gen` and `sign_honest` on wiped slots and return their results.
- **Reason:** with the seed derivation extracted, the hypothesis of `KeyBuildRefines` is a lemma, and one statement covers the signer from the secret to the bytes.
- **Plan file updated:** yes, [rust-refinement.md](rust-refinement.md), [milestones.md](milestones.md), [roadblocks.md](roadblocks.md), [layout.md](layout.md) and [`fv/Refinement/README.md`](../Refinement/README.md#the-full-signer).

## B6-C: the signed messages of the compression experiment

- **Date:** 2026-12-10.
- **Plan:** [stretch-b6.md](stretch-b6.md) bounded the BLAKE2b term by $(q_b^2 + 2 q_b)/2^{512}$ for $q_b$ BLAKE2b compressions in the run, signing included, and did not say what bounds the signer's share.
- **Implementation:** `Compression.Adversary.QueryBound` has the field `signLength`: no signing query on a message of $2^{64}$ bytes or more. The loss `ROM.B6C.lossC` takes the BLAKE2b term at $q_b = q + 2^{96} q_s + 2^{64}$.
- **Reason:** the signer hashes a message up to $2^{33}$ times, and its compressions grow with the length of the message, which $q$ and $q_s$ do not bound. Two long signed messages reach one chaining value inside the signer's chains with a probability that grows with their length, and the simulation loses that probability.
- **Plan file updated:** yes, [stretch-b6.md](stretch-b6.md#the-transfer).

## B6-C: one table of presampled values for BLAKE2s

- **Date:** 2026-12-10.
- **Plan:** [stretch-b6.md](stretch-b6.md) sampled $h_S$ and the $N_S$ values $h_b$, rerouted final compressions at $h_S$ with counter 106 or 126 and at $h_b$ with counter 86, and gave G the loss $N_S (N_S - 1)/2^{257}$.
- **Implementation:** the simulator (`ROM/B6CSim.lean`) samples the $N_S + 1$ values of the seed block of S and of $B_S$ as one table (`firstBlocks`), and reroutes a final compression at any of them that completes a message after its first block, whatever its counter (`decodeFinal`). The loss is the probability that the table is not injective, $\binom{N_S + 1}{2} 2^{-256} = (N_S + 1) N_S / 2^{257} < 2^{-160.98}$ (`ROM.B6C.lossC`).
- **Reason:** one table and one event. A rerouting by the completed message is injective as soon as the table is, so the seed block needs no counter of its own.
- **Plan file updated:** yes, [stretch-b6.md](stretch-b6.md#in-lean).

## Compositional finish: the notions are standard-model experiments

- **Date:** 2026-12-10.
- **Plan:** [assumptions.md](assumptions.md) listed the rows A-… as definitions of `Surface/Notions.lean` and did not say in which model, and [layout.md](layout.md) placed T6-B above the ROM line.
- **Implementation:** each notion of `Surface/Notions.lean` is a `ProbComp Bool` for a hash family `H : Hashes Id`, with the hash a function. A second stage has no oracle and receives the list of challenge queries. DIST and the disjointness of challenge and collection tweaks are one condition, `Valid`, on all queries of the first stage, checked at the end; the games have no cap on the number of targets. The file defines its own two-stage games and does not use VCVio's `SM_DT_*` games: in those the attacked function and the collection share one tweak type, and a member whose tweak is (role, address) would be evaluated at tweaks of other roles. PRF is VCVio's `PRFScheme.prfAdvantage`.
- **Reason:** T6-B is a statement for every fixed hash family, and `Bonsai/` may not import the oracle declaration. The classical bounds of T7-B are for the same experiments run on a table that is sampled, which is not done.
- **Plan file updated:** yes, [assumptions.md](assumptions.md#the-notions-for-bonsai).

## Compositional finish: RB-T8 by the role in the tweak

- **Date:** 2026-12-10.
- **Plan:** [roadblocks.md](roadblocks.md) left two options for RB-T8: the tweak (role, address) in the collection notions, or an address type of its own for the digit hash.
- **Implementation:** the first. `Surface.Notions.Tweak` is `Role × Address`; the members F, H and T take addresses, and the member G takes one-time keys, by the address of their digit hash. The specification, the vectors and the Rust code are unchanged. T8 uses the fact as the hypothesis `Counter.Lawful.gtweak_ne`, which `Bonsai.Collection.wotsC_lawful` proves by the role.
- **Reason:** a specification change would move the vectors and the refinement proofs, and the direct finish does not need it.
- **Plan file updated:** yes, [roadblocks.md](roadblocks.md#roadblocks), [open-items.md](open-items.md).

## Compositional finish: T2 with uniform secrets and w − 2 SM-UD terms

- **Date:** 2026-12-10.
- **Plan:** [assumptions.md](assumptions.md) gave A-UD-F the factor $w$ of [HK22], and [review-guide.md](review-guide.md#node-map) placed T1 and T2 in `Roadmap/T1.lean` and `Roadmap/T2.lean`.
- **Implementation:** T2 (`Roadmap.Wots.Scheme.advantage_le`) is the statement of [BDGHMS23] Security Theorem 1, for WOTS-TW with uniform secrets: no PRF term, and a sum of $w - 2$ SM-UD advantages, one for each explicit hybrid adversary `udRed k`, in place of $w - 2$ times the advantage of an adversary that draws the hybrid index. At Bonsai that is six terms (`Bonsai.Collection.wotsC_advantage_le`). `Roadmap/T1.lean` holds the scheme and the extraction for one instance (`forgery_cases`), not a theorem for one signing query: T1 is T2 for an adversary with one signing query. The games and reductions are in `Roadmap/WotsGames.lean`, and the two halves of the proof in `Roadmap/T2Hybrid.lean` and `Roadmap/T2Final.lean`. The proof of T8 is in `Roadmap/T8Proof.lean`, over the definitions of `Roadmap/T8.lean`.
- **Reason:** the PRF hop for the secrets is made once in the game sequence of T6-B, before the one-time keys are reached. A sum over explicit adversaries needs no uniform index and loses nothing.
- **Plan file updated:** yes, [review-guide.md](review-guide.md#node-map), [lemmas.md](lemmas.md#reductions-standard-model-compositional-finish), [layout.md](layout.md).

## Compositional finish: L7 for T-openPRE, and one PRF term for SK.prf

- **Date:** 2026-12-10.
- **Plan:** [assumptions.md](assumptions.md) had A-FORS-SK as three times SM-TCR plus SM-DSPR, and A-PRF-MSG and A-PRF-SIB as two rows. [roadblocks.md](roadblocks.md) kept L7 pending until [BHK+19] was obtained.
- **Implementation:** `Surface/Notions.lean` defines T-openPRE (`openPre`): SM-PRE whose second stage may open targets. L7 (`Roadmap.L7.openPreAdvantage_le`) bounds it by SM-DSPR plus three times SM-TCR for every member of every collection, so the term of the game sequence for the unopened FORS secrets is a T-openPRE advantage, and L7 turns it into the row of the plan. L6 is its case without opening. The proof was written from Claim 23 of [BHK+19], read from the copy of the paper at sphincs.org, and from the EasyCrypt reductions; it uses a symmetry of the hidden message of an unopened target instead of the decomposition by the number of preimages. `prfPrf` is one keyed function for both labels of SK.prf, so A-PRF-MSG and A-PRF-SIB are one PRF advantage.
- **Reason:** the reduction of the game sequence must reveal the secrets that signatures open, which is what T-openPRE states. One key has one PRF hop.
- **Plan file updated:** yes, [assumptions.md](assumptions.md#the-notions-for-bonsai), [roadblocks.md](roadblocks.md#roadblocks).

## Compositional finish: the experiment of T6-B and the state of the theorem

- **Date:** 2026-12-10.
- **Plan:** [proof-compositional.md](proof-compositional.md) stated T6-B as one inequality with adversaries that exist, and [layout.md](layout.md) placed it in `Bonsai/T6B.lean` and the parametric T6 in `Roadmap/T6.lean`.
- **Implementation:** `Bonsai/T6B.lean` defines the experiment for a fixed hash family `H : Hashes Id` with its own adversary type, whose `main` has the type of `Surface.Games.Adversary.main`; `ROM/T7B.lean` proves that it is `Surface.Games.experiment` with every hash query answered by a table. T6-B is proven up to `game2` (`Bonsai.T6B.advantage_le_game2` in `Bonsai/T6BKeys.lean`), with the three PRF adversaries as definitions. The hops from `game2` are not started, T6-B is not stated in `Surface/Statements.lean`, and `Roadmap/T6.lean` stays a header. The parts of T6-B that do not depend on Bonsai are parametric: T2, T8, L6 and L7 hold for every collection.
- **Reason:** `Bonsai/` may not import `Surface/Games.lean`, which imports the oracle declaration. A statement with adversaries that only exist is true of every scheme in the standard model, so the theorem can be stated only once each reduction is a definition.
- **Plan file updated:** yes, [proof-compositional.md](proof-compositional.md#what-remains).

## Compositional finish: game3, the constant and T7-B

- **Date:** 2026-12-10.
- **Plan:** [proof-compositional.md](proof-compositional.md) expected $c \approx 2^{4.5}$ and a T7-B that substitutes the generic bounds into T6-B.
- **Implementation:** `Bonsai/T6BGame3.lean` and `Bonsai/T6BSplit.lean` turn `game2` into `game3`, with the secrets and derived siblings sampled first, and split its win into nine events (`Bonsai.T6B.advantage_le_events`); the collision events are classified by the honest call of `Bonsai.CollisionEvent` rather than by the constructors of `XmssEvent` and `ForsEvent`. `Bonsai/T6BGame3.lean` declares `FinEnum` instances for `AddrType` and `Address`, so that the tables are uniform functions of the address. `Numerics/Num3C.lean` computes the constant from the classical constants of the terms: $\tfrac{153}{8} + 2^{-160}$ and $\tfrac{81}{4} + 2^{-160}$, with $c_0 = 1$ because the generic bounds have the form $(q + 1)/2^{160}$. T7-B is not started: the notions evaluate the hash as a function, so their advantages cannot be bounded by a count of hash queries.
- **Reason:** the reductions of the collision classes need the honest structure fixed before the adversary runs, as the direct finish needed the phase `pre`. The constant counts $w - 2 = 6$ SM-UD terms, where the notes count $w$.
- **Plan file updated:** yes, [proof-compositional.md](proof-compositional.md#what-remains), [lemmas.md](lemmas.md), [goals.md](goals.md#one-game-sequence-three-finishes).

## Compositional finish: T7-B deferred

- **Date:** 2026-12-10.
- **Plan:** [proof-compositional.md](proof-compositional.md) had T7-B substitute the generic bounds B1 to B5 into T6-B, and release the result as a `CustodyBound` or `RegularBound` theorem if the shape fits.
- **Implementation:** T7-B is not done. The notions stay standard-model experiments for a fixed hash family. T6-B is completed with them; the generic bounds would need the notions over a hash oracle, recorded as an option in [open-items.md](open-items.md). `Numerics/Num3C.lean` keeps the arithmetic of the constant.
- **Reason:** classically T7-B would restate the direct finish with a worse constant, about 155.7 bits against the 158.91 and 158.51 bits of the proven shared-budget finish, and it needs a redesign of a reviewed surface file. T6-B has the shape that carries over to quantum statements, with the generic bounds as hypotheses.
- **Plan file updated:** yes, [proof-compositional.md](proof-compositional.md#what-remains), [goals.md](goals.md), [open-items.md](open-items.md).

## B6-C: the simulator keys its BLAKE2b chaining values by chain

- **Date:** 2026-12-10.
- **Plan:** [stretch-b6.md](stretch-b6.md#blake2b) had the simulator answer a nonfinal compression that extends a known chain with a fresh answer of its own, keyed by the compression query, which then becomes a known chain.
- **Implementation:** the simulator's randomness is one lazily sampled table, `tapeSpec`: the hash oracles, its own answer at each compression query, and one chaining value for each chain of BLAKE2b blocks, keyed by the key length and the blocks. A nonfinal compression that extends a known chain reads the chaining value of the longer chain. The decoder also checks the key length of the chain's initial state.
- **Reason:** keyed by chain, an honest BLAKE2b hash and the simulator read the same table entry for the same chain, so the eager game of the proof samples the chaining values inside an honest hash at the entries that the simulator reads, and the coupling needs no relabelling.
- **Plan file updated:** yes, [stretch-b6.md](stretch-b6.md#in-lean).

## B6-C: one domination instead of per-role statements

- **Date:** 2026-12-10.
- **Plan:** [stretch-b6.md](stretch-b6.md#the-transfer) proved the simulation bound from one statement per role (the simulator, run on a composed role, answers as that role's oracle) and a coupling of the two experiments, with a BLAKE2b loss of $\sum_{i=1}^{q_b} (2i + 1)/2^{512}$.
- **Implementation:** one experiment `xExp` runs under four handlers: the compression experiment, the experiment of the simulated adversary, and a lazy and an eager game between them. The lazy game projects to the simulated adversary, a fill of its listed entries intertwines it with the eager game, and the eager game dominates the compression experiment until a bad event (`DomE`, VCVio's `QueryImpl.DominatedUntilBad`), proven by query class rather than by role. The bad event is bounded in the lazy game followed by the fill, at most $k + 2$ forbidden values at the $k$-th event, which gives the same $(q_b^2 + 2 q_b)/2^{512}$. The two compression counts are weighted budgets of the experiment (`keyGen_charge`, `sign_charge`, `xExp_charge`).
- **Reason:** the chaining values inside the honest hashes have no counterpart in the idealized run; the eager game samples them, and the lazy game shows that the adversary's view does not depend on them. A domination per query class covers every role at once.
- **Plan file updated:** yes, [stretch-b6.md](stretch-b6.md#in-lean).

## B6-C: release theorems of the compression model

- **Date:** 2026-12-10.
- **Plan:** [review-guide.md](review-guide.md#ci) accepted as release statements only `Completeness`, `CustodyBound` and `RegularBound` of `Surface/Statements.lean`.
- **Implementation:** the gate of `Audit.lean` also accepts `CustodyBoundC` and `RegularBoundC` of `Surface/Compression.lean`, each checked against the module that declares it; the other checks are unchanged. `custody_releaseC` and `regular_releaseC` are release theorems, with the loss of B6-C written out in $\eta$.
- **Reason:** the simulation bound is proven, so the release statements of the compression model are closed theorems. `Surface/Compression.lean` is a surface file not yet recorded in `REVIEWED`.
- **Plan file updated:** yes, [review-guide.md](review-guide.md#ci), [goals.md](goals.md#security-level), [milestones.md](milestones.md).

## Compositional finish: the form and the terms of T6-B

- **Date:** 2026-12-10.
- **Plan:** [proof-compositional.md](proof-compositional.md) stated T6-B as $\mathrm{Adv}(\mathcal A) \le \sum_i \mathrm{Adv}_i(\mathcal B_i) + \Pr[\text{I collision}] + \Pr[\text{exhaustion}]$, with the exhaustion event on the path of the forgery, and [layout.md](layout.md) placed the statement in `Surface/Statements.lean`.
- **Implementation:** `Surface.Statements.StandardModel mode bound` is the form of the statement, with the bound a parameter; `Audit.lean` states `t6b_custody` and `t6b_regular` at `Bonsai.T6B.bound`, whose adversaries are definitions of `Bonsai/`. The bound has no term for a collision of the first digest stage I: that event belongs to the generic bound of ITSR. Its exhaustion term is `Bonsai.T6B.exhaustion H mode`, the probability that some one-time key at a leaf of a built slice has an exhausted honest counter search, over the public seed and the tables of the key; it contains the event on the path of the forgery. The one-time signature events of the direct finish (digit-hash collision, chain collision, hidden chain value) are replaced by one event, a forgery of the WOTS+C game (`Bonsai.WotsForgery`), from a second extraction (`Bonsai/ExtractionW.lean`). SM-TCR of F appears three times, for three adversaries: at the FORS leaves, in the chains (T2), and three times inside L7. A-PREU-H is in the bound for both key modes.
- **Reason:** `Surface/` does not import proof modules, so the adversaries cannot be named in `Surface/Statements.lean`. The signing oracle of the WOTS+C game gives no public key when its counter search fails, so the reduction is exact only on the keys without an exhausted search, and the event must not depend on the forgery. T8 and T2 contain L1 and CHAIN, so the extraction for T6-B stops at the forgery.
- **Plan file updated:** yes, [proof-compositional.md](proof-compositional.md#what-is-proven), [layout.md](layout.md).

## Compositional finish: target counts

- **Date:** 2026-12-10.
- **Plan:** [review-guide.md](review-guide.md#target-counts) and [assumptions.md](assumptions.md) give each term of T6-B the count of Table 2, and [lemmas.md](lemmas.md) attaches a count lemma to each reduction.
- **Implementation:** the counts are proven for the adversaries against SM-TCR of H, of T over 18 and over 53 nodes and of F at the FORS leaves ($q_4$ to $q_7$) and against T-openPRE ($q_8$), as bounds on the list of targets in every outcome of the first stage (`Bonsai/T6BCounts.lean`, `Bonsai/T6BCountsOpen.lean`). `HonestCall` admits positions outside the hypertree, so the counts use a second characterization of the calls of the honest structure (`Bonsai/T6BCountsScope.lean`). `redWots` asks its signing oracle at every position ($3 \cdot 2^{64}$ instances) and `redSibling` asks a target at every address ($7 \cdot 2^{168}$), more than $q_G$ and $q_{\text{sib}}$. The query counts of the ITSR and PRF adversaries are not stated.
- **Reason:** asking at every position makes the cells of the second stage of `redWots` correct everywhere, with no statement about which positions signing reads; asking at every address makes the first stage of `redSibling` independent of the key mode. The notions have no cap on the number of targets, so T6-B holds as stated.
- **Plan file updated:** yes, [proof-compositional.md](proof-compositional.md#what-remains), [assumptions.md](assumptions.md#the-notions-for-bonsai).

## Compositional finish: the targets of the WOTS+C term and of the derived siblings

- **Date:** 2026-12-10.
- **Plan:** [proof-compositional.md](proof-compositional.md) required the targets of each reduction of T6-B to be at most its count of Table 2, and recorded that `redWots` asked its signing oracle at every position ($3 \cdot 2^{64}$ instances) and `redSibling` a target at every address ($7 \cdot 2^{168}$).
- **Implementation:** `redWots` asks the signing oracle at the one-time keys of the hypertree only (`Counts.InHypertree`, `Wots.keys`), each once through its memo, and reads a chain end only at such a key; signing reads the chain ends of keys only (`cellTail_eq_detailTail` with its reads restricted to trees of the hypertree). Its first stage makes at most $q_G$ signing queries on every path, stated with VCVio's `IsQueryBoundP` (`isQueryBoundP_redWots`), and `Roadmap/WotsCounts.lean` carries such a bound through the reductions of T8 and T2 to their targets: $q_G$ for S-TCR(Prop), $q_2$ for SM-UD and SM-PRE, $q_3$ for SM-TCR. For a regular key the passes also ask the keys outside the built slices: the count $q_G$ holds for both modes without the restriction to them. The residual event `ResidualEvent.siblingPreimage` (`Bonsai/EventSplit.lean`) has the field `live`, the liveness of the leaves of the path above the sibling, which the extraction already gives; `redSibling` asks a target at the derived siblings of the built trees, at most $q_{\text{sib}}$, and none for a custody key, so its advantage for a custody key is 0 (`preUAdvantage_sibling_custody`). The statement of T6-B and the terms of `Bonsai.T6B.bound` are unchanged: the two adversaries are restricted in place. `Bonsai/T6BCountsWots.lean` makes `Wots.choose` locally irreducible.
- **Reason:** the extraction produces forgeries at positions of a path and siblings of trees whose leaves above are live, so the restricted reductions are exact. An elaborator that unfolds the first stage of `redWots` to check an expected type evaluates the uniform sampling of its tables over all addresses.
- **Plan file updated:** yes, [proof-compositional.md](proof-compositional.md#target-counts), [review-guide.md](review-guide.md#target-counts), [assumptions.md](assumptions.md#the-notions-for-bonsai), [milestones.md](milestones.md), [layout.md](layout.md).

## Compositional finish: the queries of the ITSR and PRF adversaries

- **Date:** 2026-12-10.
- **Plan:** [review-guide.md](review-guide.md#target-counts) gives $q_K = 2$ for the key derivation from K, $q_1$ for the secrets from SK.seed, $q_{\text{sib}}$ and the randomizer candidates for SK.prf, and $q_s$ for the signing queries; [proof-compositional.md](proof-compositional.md) recorded that the query counts of the ITSR and PRF adversaries were not stated.
- **Implementation:** `redK` makes at most $q_K = 2$ function queries on every path (`Bonsai.T6B.isQueryBoundP_redK`), and `redItsr` at most $q_s$ ITSR queries for an adversary with at most $q_s$ signing queries (`Bonsai.T6B.isQueryBoundP_redItsr`; `ROM.T6B.isQueryBoundP_redItsr` for `Surface.Games.Adversary.QueryBound`). The ITSR game has no oracle for D in the standard model, so `redItsr` has no D-query count. The function queries of `redSeed` and `redPrf` are not bounded in Lean: their inputs are the secrets of the hypertree (at most $q_1$ distinct) and the randomizer candidates and derived siblings, but key generation and every signing query recompute them, and a regular key draws up to $2^{32}$ candidates per signing query.
- **Reason:** the bounds for `redK` and `redItsr` follow from the structure of the attack: after the seed derivations the signer does not use the primitive of 40-byte keys, and `redItsr` keeps the randomizer of each message. The bounds for `redSeed` and `redPrf` need a statement about every routed call of key generation and of signing.
- **Plan file updated:** yes, [proof-compositional.md](proof-compositional.md#target-counts), [review-guide.md](review-guide.md#target-counts), [milestones.md](milestones.md).

## Compositional finish: the function queries of the PRF adversaries for SK.seed and SK.prf

- **Date:** 2026-12-10.
- **Plan:** [assumptions.md](assumptions.md) counts $q_1$ queries for A-PRF-SEED, $q_s \cdot$ candidates for A-PRF-MSG and $q_{\text{sib}}$ for A-PRF-SIB, and [proof-compositional.md](proof-compositional.md) recorded that the function queries of `redSeed` and `redPrf` were not bounded.
- **Implementation:** the bounds are on the distinct inputs. In a run of `redSeed` with the public seed $S$, every function query is at $S$ and an address of `secretSet`, at most $q_1$ addresses (`allQueriesSatisfy_seedRun`, `card_secretSet_le`). In a run of `redPrf` with the public seed $S$, every function query is the input of a derived sibling at an address of `sibAddrs mode` (at most $q_{\text{sib}}$, none for a custody key) or of a randomizer candidate (`allQueriesSatisfy_prfRun`), and for an adversary with at most $q_s$ signing queries the other queries are at most $q_s$ for a custody key and $2^{32} q_s$ for a regular key, counted with repetition (`isQueryBoundP_prfRun`). The statements for the adversaries themselves (`allQueriesSatisfy_redSeed`, `allQueriesSatisfy_redPrf`, `isQueryBoundP_redPrf`) do not name the seed, which the adversary samples first. The count of the regular key uses the fuel $2^{32}$ of the search, not its expected 512 candidates. The number of queries with repetition of `redSeed` and of the sibling queries of `redPrf` is not stated. The proofs use a graded cost judgement on the calls of the honest signer (`Bonsai/T6BCost.lean`), and `ROM/T6B.lean` imports `Bonsai/T6BQueriesPrf.lean` for `ROM.T6B.isQueryBoundP_redPrf`, so `Audit.lean` keeps its imports and its release lines.
- **Reason:** key generation and every signing query recompute the secrets and the derived siblings of the trees they read, so their number with repetition grows with $q_s$. Repeated queries to the function oracle of a PRF experiment get the same answer in both worlds, so the distinct inputs are the count that the PRF terms need. The bound on the candidates follows the search: a custody key accepts the first candidate, and a regular key stops at a live position or after $2^{32}$ candidates.
- **Plan file updated:** yes, [proof-compositional.md](proof-compositional.md#target-counts), [review-guide.md](review-guide.md#target-counts), [assumptions.md](assumptions.md#the-notions-for-bonsai), [lemmas.md](lemmas.md), [milestones.md](milestones.md), [layout.md](layout.md).

## Specification: one hash field, the master key, named types and sizes from the parameters

- **Date:** 2026-12-10.
- **Plan:** [layout.md](layout.md) lists the files of `Surface/Spec/` with `Hashes m`, `subtree` and `foldPath`. The specification had one field of `Hashes m` for each of the four primitives and a function `Hashes.query` by cases on the point; the enumeration `SeedRole` for the two seed derivations; the secret K as `Vector UInt8 40`; the sizes and offsets of `Params.lean` as numbers; and the numbers 10, 18, 53 and 3 in the types of signatures, digits and layers.
- **Implementation:**
  - **Hashes.** `Hashes m` has the single field `query : (point : Point) → m point.Out`. `Point.Out` is an `abbrev`, so the answer type at a constructor reduces to `Node` or `Digest512`. `Hashes.blake2`, `Hashes.compression` and the families of the proofs that treat the primitives differently define `query` by cases on the point; `Hashes.oracle`, `Hashes.logging`, `Hashes.map` and `Hashes.ofImpl` are one line. A proof that named a field writes `H.query (.blake2s input)`. The key of `Point.blake2bKey20` is written `Vector UInt8 20`.
  - **The master key.** `MasterKey` is a structure around the 40 bytes of K. `Call.seed`, `Hashes.seed`, `deriveSeeds`, `keyGen` and `Concrete.keyGen` take it. `SeedRole` is removed: `Call.seed` and `Hashes.seed` carry the role byte, and `MasterKey.skSeed` and `MasterKey.skPrf` are the derivation with role byte 0 and with role byte 1. The decoder `Bonsai.Enc.decode` reads the role byte back, so `decode_seed` holds for every byte. The experiments (`Surface/Games.lean`, `Surface/Compression.lean`, `Bonsai.T6B.experiment`) sample 40 uniform bytes and pass them to `keyGen` as the master key; the key of the PRF scheme `prfK` and the transcript of the direct finish keep the bytes. `Refinement.secretOf` returns a `MasterKey`.
  - **Named types.** `Digest512` (`Bytes.lean`) is the 64 bytes of a BLAKE2b-512 digest, `HypertreeIndex` (`Address.lean`) the 32-bit index J, `ForsIndices` (`Digest.lean`) the eighteen FORS indices and `AuthPath n` (`Merkle.lean`) an authentication path of `n` siblings. All four are `abbrev`s. `Signature.lean` imports `Merkle.lean` for `AuthPath`.
  - **Sizes.** `publicKeyBytes`, `forsProofBytes`, `otsBytes`, `signatureBytes`, `offsetFors`, `offsetOts` and `offsetPath` are expressions in the parameters, with the new `layerBytes` for one layer of a signature. `Bonsai/Sizes.lean` states the numbers as the lemmas named `_val`, and `offset_table` is unchanged.
  - **Parameters in types.** The types of `Surface/Spec` use `forsHeight`, `forsTrees`, `chains` and `numLayers` for 10, 18, 53 and 3. The definitions over cells in `Bonsai/Cells.lean` use the same spelling. Literals remain where the specification states a number directly: the byte widths in the definitions of `Node`, `Digest512` and `MasterKey`, the zero padding of F, H, T and D, the mask `0xFE008080`, the range `2^32` of a counter and the 32 bits of J.
  - **Renames.** `leadingBitZero` is `isLeadingBitZero`. `foldPath` is `rootFromPath`, and its lemmas follow (`rootFromPath_subtree`, `rootFromPath_cons`, …). The arguments `leaf` and `parent` of `subtree` and `prunedSubtree` are `leafAt` and `hashParent`, and the argument `sibling` of `prunedSubtree` is `siblingAt`.
  - **Docstrings.** `Address.lean` has the table of the seven address types, `Hash.lean` the monads at which `Hashes` is instantiated, `Wots.lean` a diagram of a one-time key, `Merkle.lean` diagrams of `subtree` and `rootFromPath`, and `Signature.lean` the names of the round-trip theorems of `Bonsai/Codec.lean`.
- **Reason:** a hash family is a function on points, so the oracle instance is the oracle itself and a family that treats the primitives alike is not written four times. K is used for the two seed derivations and nothing else, and a type of its own keeps other 40-byte strings out of key generation. One call with a role byte keeps the table of calls at the ten rows of spec section 3. Sizes and types written with the parameters are compared with the parameter table of spec section 2 by reading them, and the numbers stay in the docstrings and in `Bonsai/Sizes.lean`. `Audit.lean` prints the same nine release lines; inside the statements, `Completeness` quantifies over `K : MasterKey` and the experiments pass the sampled bytes as the master key. `vectors/kat.json` and the output of `tracedump` are byte-identical.
- **Plan file updated:** yes, [layout.md](layout.md); also `fv/Refinement/README.md`, which quotes the statements.

## Specification: one file per component

- **Date:** 2026-12-11.
- **Plan:** [layout.md](layout.md) listed fourteen files under `Surface/Spec/`. The definitions of a component were in the files of the operations that call them: the FORS leaf, parent and public key and `treeParent` in `Verify.lean`, the FORS secret, `forsSign`, the one-time attempt, counter and signature and `xmssSign` in `Sign.lean`, the one-time secrets and leaves and `xmssTree` in `KeyGen.lean`, and `prunedSubtree` and `derivedSibling` in `Pruning.lean`. `Sign.lean` imported `KeyGen.lean`, which imported `Verify.lean`.
- **Implementation:** eighteen files, one for each component. No definition changed: each declaration has the name, the namespace `Surface.Spec`, the statement and the body it had, and only its file differs.
  - **New files.** `Counter.lean` has `searchFrom` and `smallestCounter` (from `Sign.lean`). `Keys.lean` has `Seeds`, `SecretKey` and `SecretKey.publicKey` (from `KeyGen.lean`). `Fors.lean` has `ForsProof` (from `Signature.lean`), `forsSecret`, `forsTree` and `forsSign` (from `Sign.lean`), and `forsLeaf`, `forsParent`, `forsPublicKey`, `forsRootFromProof` and `forsPublicKeyFromSig` (from `Verify.lean`). `Xmss.lean` has `XmssSig` (from `Signature.lean`), `treeParent` and `xmssRootFromSig` (from `Verify.lean`), `derivedSibling` (from `Pruning.lean`), `xmssTree` and `xmssRoot` (from `KeyGen.lean`) and `xmssSign` (from `Sign.lean`).
  - **Existing files.** `Wots.lean` gains `otsSecret`, `otsChainValue` and `otsLeaf` (from `KeyGen.lean`), `otsAttempt`, `otsCounter` and `otsSign` (from `Sign.lean`) and `otsPublicKeyFromSig` (from `Verify.lean`). `Merkle.lean` gains `prunedSubtree` (from `Pruning.lean`). `Signature.lean` gains `Signature.omittedSiblings` (from `Pruning.lean`) and keeps `Signature`, `Signature.counters`, the codec of all parts of a signature and `PublicKey.decode`.
  - **What remains.** `Pruning.lean` has `prunedPositionBits`, `isLive`, `acceptsPosition`, `builtHeight` and `inLiveSlice`, and imports no hash. `KeyGen.lean` has `deriveSeeds` and `keyGen`. `Sign.lean` has `randomizerCandidate`, `findRandomizer`, `SignDetail`, `signDetail`, `sign` and `signedNode`. `Verify.lean` has `verifySignature` and `verify`.
  - **Imports.** `KeyGen.lean`, `Sign.lean` and `Verify.lean` import the components they name, and none of them imports another. `Concrete.lean` imports `KeyGen.lean`. Outside the specification, `Surface/Games.lean` imports `KeyGen.lean` and `Verify.lean` beside `Sign.lean`, `Bonsai/Natural.lean` imports `KeyGen.lean`, and `Bonsai/Positions.lean` imports `Signature.lean`. No proof changed.
- **Reason:** a reviewer who compares the specification with `docs/spec.md` or with the Rust code reads one component at a time, and the signing and the verification of a component share their hashes, so they belong in one file. `Verify.lean`, the file that the Rust verifier is compared with, is down to the two functions of spec section 6. The definitions were moved and not rewritten because every sharing that a rewrite would add is already a shared definition (`smallestCounter`, `subtree`, `rootFromPath`, `chain`, `qualifies`, the public-key hashes), and a change of `signDetail`, `verifySignature` or `otsPublicKeyFromSig` would be paid in the proofs that unfold them. `Audit.lean` prints the same nine release lines and `Refinement/` the same ten, and `vectors/kat.json` and the output of `tracedump` are byte-identical.
- **Plan file updated:** yes, [layout.md](layout.md#project-layout), with the reasons for the split and the imports.

## Assumptions: one file, and the signing budget as a plain premise

- **Date:** 2026-12-11.
- **Plan:** [assumptions.md](assumptions.md#hypotheses-on-signers-and-game-semantics) and [layout.md](layout.md) had the file `Surface/SignerHyp.lean` with the structure `Surface.SignerHyp mode qs`, whose one field `budget` was the signing budget. `Statements.Bound`, `Statements.LowerOrder` and `Compression.BoundC` had the premise `SignerHyp mode qs`. The docstring of the file named three requirements on signers, of which the structure held one.
- **Implementation:** the file is `Surface/Assumptions.lean`. Its docstring lists everything that the release statements on security assume, each with its kind and the file that states it: the models A-ROM (`Surface/Oracle.lean`) and B6-C (`Surface/Compression.lean`); the premises `Adversary.QueryBound` (`Surface/Games.lean`) and the signing budget; and the two properties that `Games.experiment` has by construction, the smallest qualifying counter and one key with a public seed of its own. The file defines `signingBudget` and nothing else. The structure `SignerHyp` is removed, and the three definitions have the premise `qs ≤ signingBudget mode`. The release statements say what they said: `SignerHyp mode qs` was equivalent to its field. The nine release lines of `Audit.lean` are unchanged, and the command `#release` and `scripts/ci_checks.py` are unchanged; `lakefile.toml` names the module `Surface.Assumptions`.
- **Reason:** a reviewer asks one question of a release theorem, what it assumes, and the answer was spread over the docstrings of four files, with a structure whose name promised more than its one field. The list is complete because a release theorem has no hypotheses of its own, so everything it assumes is in the definitions of its statement. The definitions stay with what they define, and the list points to them. A premise written as an inequality is read in the statement, without opening a structure. The smallest-counter rule and the per-key seed are not premises: they are properties of the signing oracle and of key generation in the experiment, and a hypothesis for them would need an experiment with an arbitrary signer or several keys.
- **Plan file updated:** yes, [assumptions.md](assumptions.md#hypotheses-on-signers-and-game-semantics), [layout.md](layout.md), [review-guide.md](review-guide.md#ci).

## Statements: the security parameter is a definition

- **Date:** 2026-12-11.
- **Plan:** [goals.md](goals.md#security-level) writes the bound with $2^{160}$, and `Statements.Bound`, `Statements.LowerOrder` and `Compression.BoundC` had the literal `2 ^ 160`.
- **Implementation:** `Surface.Statements.securityBits` is `8 * nodeBytes`, the bits of a node, and the three definitions are written with `2 ^ securityBits`. The value is 160 by computation, so the statements say what they said. The constants of the release theorems remain numerals (`41 / 8 + 2 / 2 ^ 160` and the others), and the nine release lines of `Audit.lean` are unchanged. There is no theorem `securityBits = 160` in `Surface/`: the docstring gives the value, and the proofs use `ROM.securityBits_eq`, which is `rfl`. The lower-order terms and the losses of the compression model keep their own exponents (512, 513, 256), which are sizes of BLAKE2 and not the security parameter.
- **Reason:** the 160 of the bound is the size of a node in bits, and a definition says so where a literal does not. It is defined with the statements, not in `Surface/Spec/Params.lean`, because no function of the specification reads it.
- **Plan file updated:** yes, [goals.md](goals.md#security-level), [layout.md](layout.md).

## Cost model: the convention on the verification is stated

- **Date:** 2026-12-11.
- **Plan:** [goals.md](goals.md#security-level) said that the cost $q$ includes the hashes that verify the forgery, without the reason and without the case of an adversary that does not verify.
- **Implementation:** no definition and no statement changed. `Adversary.QueryBound` still bounds the hash queries of `Adversary.forgeAndVerify`, and the release theorems still have $c_0 = 0$. The docstrings of `Surface/Games.lean` and [goals.md](goals.md#security-level) state the convention: counting the verification is the standard assumption of random-oracle proofs, made without loss of generality; an adversary whose program makes $q'$ hash queries and that does not verify is covered with $q = q' + V$, where $V = 656$ is the largest number of hash queries of `verify`; and the convention differs from the $(q + 1)/2^n$ of T7 in `fv/sphincs-roadmap.typ`, where the 1 is the output point of one reduction. $V$ is a count of the hash calls of `Surface/Spec/Verify.lean` (2 for the digest, 199 for FORS, and 149, 149 and 157 for the layers); it is stated in prose and is not a theorem. `Surface/Compression.lean` says that the compression model counts the verification for a further reason: the compressions of a verification grow with the length of the forged message, so no constant accounts for them.
- **Reason:** a reader who expects $q$ to count the adversary's queries alone reads $c_0 = 0$ as an omission. The form `c · (q + c₀)` keeps the constant $c_0$, which is 0 under this convention and 1 for the generic bounds of the compositional finish.
- **Plan file updated:** yes, [goals.md](goals.md#security-level), [assumptions.md](assumptions.md#hypotheses-on-signers-and-game-semantics).

## Surface: a reading guide to VCVio, with examples

- **Date:** 2026-12-11.
- **Plan:** [layout.md](layout.md) says that `Surface/` contains no proofs.
- **Implementation:** the docstring of `Surface/Oracle.lean` explains `OracleSpec`, `OracleComp`, `HasQuery`, `QueryImpl` and `simulateQ`, and the docstring of `Surface/Games.lean` reads the query interface of the adversary, the logged signing oracle, the definition of the advantage and `IsQueryBoundP`. `Surface/Oracle.lean` ends with the namespace `Oracle.Demo`: the programs `checkDigest` and `hashTwice`, the handler `fixed`, and three `example`s proven by `rfl`. No definition or statement uses them.
- **Reason:** the security statements are written with VCVio, and a reviewer of the statements need not know the library. An example that the compiler checks cannot drift from the library as prose can. The three `example`s are the only proofs in `Surface/`; they are unnamed, so nothing can depend on them.
- **Plan file updated:** yes, [layout.md](layout.md).

## Scope: QROM is future work through the compositional finish

- **Date:** 2026-12-11.
- **Plan:** [goals.md](goals.md) listed QROM proofs as out of scope, with quantum bounds only as hypotheses that cite the literature.
- **Implementation:** no proof changed. [goals.md](goals.md) and the docstring of `Surface/Statements.lean` now say that QROM proofs are outside the current scope and are future work through the compositional finish: T6-B, which is proven, with quantum generic bounds for the notions. The form `c · (q + c₀)` of the bound keeps `c₀` for that route.
- **Reason:** the compositional finish was kept for the shape that carries over to quantum statements, and a QROM statement along it is the intended next step.
- **Plan file updated:** yes, [goals.md](goals.md).
