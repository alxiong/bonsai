# Formal verification plan

This plan describes a Lean 4 formalization of Bonsai (ZPQ-B2SB-160) and its connection to the Rust implementation. It has four parts:

1. An executable Lean specification that is the reference for every implementation and generates the test vectors.
2. Theorems about the specification's functions, with no cryptographic assumptions.
3. A security theorem: an explicit EU-CMA bound for Bonsai in the classical random oracle model (ROM), under explicitly stated assumptions. Custody mode comes first, then regular mode.
4. Refinement proofs: the Rust verifier computes exactly the specification's verifier, and the Rust signer keeps the invariants the security proof needs.

The companion notes `fv/sphincs-roadmap.typ` sketch the published SPHINCS+ proofs, with the tight proof of [HK22] as Figure 1. That figure, the hop table of T6 and the notes' Tables 1, 2 and 4 are the review guide for this work ([review-guide.md](plans/review-guide.md)). Every security lemma corresponds to a node or a hop there, or to a listed Bonsai change.

This file is the entry point. The plan itself is split into the files under `plans/`, each small enough to be read whole for one task.

## First milestone

The first milestone has two results that do not depend on each other and are developed in parallel:

- **V (verifier).** A byte-for-byte refinement theorem: for all inputs, the Rust verifier returns exactly what the specification's verifier returns, and never panics or overflows ([refinement with Aeneas](plans/rust-refinement.md#refinement-with-aeneas)).
- **S (security, custody mode).** A complete proof, with no pending items, that Bonsai's custody mode is EU-CMA secure in the classical ROM. The proof follows [the game sequence](plans/proof-direct.md#the-game-sequence) and finishes each event directly in the ROM ([direct finish](plans/proof-direct.md#direct-finish)). Its bound is whatever constant the proof actually establishes, computed exactly by NUM3. Status: proven (`custody_release` in `Audit.lean`), with $c = \tfrac{41}{8} + 2/2^{160}$, a security level of about 157.64 bits.

Regular mode then extends S with pruning and randomizer grinding. It is proven too (`regular_release`), with $c = \tfrac{109}{16} + 2/2^{160}$, about 157.23 bits. Reaching $c \le 2$ (159 bits) is a research target; its proven part gives $c = \tfrac{17}{8} + 2/2^{160}$, about 158.91 bits, for custody keys (`custody_release_shared_prf`) and $c = \tfrac{45}{16} + 2/2^{160}$, about 158.51 bits, for regular keys (`regular_release_shared_prf`). Making the BLAKE2 modelling step B6 a theorem is a stretch goal. [milestones.md](plans/milestones.md) lists the order of work.

## Notation

The plan uses the notation of the notes:

- FIPS 205 parameter names: $h$, $d$, $k$, $w$, and also:
  - $h'_j$ for the height of the trees at layer $j$ (Bonsai's layers have heights 8, 8 and 16 from the bottom);
  - $a$ for the height of a FORS tree ($2^a$ leaves);
  - $\mathit{len}$ for the number of WOTS chains;
  - $T_{\mathit{len}}$ and $T_k$ for the public-key compressions.
- Lengths in bits: $n = 160$.
- Bonsai: $h = 32$, $d = 3$, $k = 18$, $a = 10$, $\mathit{len} = 53$, $w = 8$.
- "spec section N" means section N of `docs/spec.md`.

## Identifiers

Identifiers are global across all plan files. A task can name them without further context.

| Prefix | Meaning | Defined in |
| --- | --- | --- |
| D, O, L, T, B | definitions, observations, lemmas, theorems and generic bounds of the notes | `fv/sphincs-roadmap.typ` |
| G−1 to G4 | game hops of T6, with Bonsai's G−1 | [proof-direct.md](plans/proof-direct.md) |
| DIRECT-COLL, DIRECT | the joint bound of the collision classes of F, H and T; the assembly of the direct finish | [proof-direct.md](plans/proof-direct.md#the-collision-classes-of-f-h-and-t) |
| L3P, CHAIN | Bonsai's pruned-path extraction; chain extraction inside T1 | [lemmas.md](plans/lemmas.md) |
| A-… | assumptions (notions) for Bonsai | [assumptions.md](plans/assumptions.md) |
| ENC, OTS, PROB, NUM | encoding, one-time-use, probability and numeric lemmas | [lemmas.md](plans/lemmas.md) |
| FUNC | the functional theorems | [lemmas.md](plans/lemmas.md#functional-theorems) |
| LEAK | the algorithm-level leakage statement of the signer | [side-channels.md](plans/side-channels.md) |
| COUNTS | the target counts of Table 2 (`Roadmap/Counts.lean`) | [review-guide.md](plans/review-guide.md#target-counts) |
| R1 to R5, B3, B6-C | lemmas below the ROM line | [lemmas.md](plans/lemmas.md) |
| RB-… | roadblocks | [roadblocks.md](plans/roadblocks.md) |
| A1 to A4 | address checks on the Rust code | [address-uniqueness.md](plans/address-uniqueness.md) |
| V, S | the two results of the first milestone | this file |
| [Key] | sources | [sources.md](plans/sources.md) |

## Plan files

| File | Contents | Read when |
| --- | --- | --- |
| [goals.md](plans/goals.md) | cost model and security level, the research target $c \le 2$, the three ways to finish the proof, scope | starting any security task |
| [sources.md](plans/sources.md) | papers, VCVio and earlier Lean work, with what each is used for | a task cites a source |
| [review-guide.md](plans/review-guide.md) | anchors in the notes, node map, Bonsai departures, target counts, CI gates | reviewing a Lean statement, or changing CI |
| [assumptions.md](plans/assumptions.md) | the notions for Bonsai, the random-oracle declaration, signer hypotheses and exhaustion semantics | writing `Surface/` definitions |
| [proof-direct.md](plans/proof-direct.md) | the game sequence and the direct finish (milestone S) | working on the custody or regular security proof |
| [proof-coverage.md](plans/proof-coverage.md) | FORS coverage: the arithmetic (NUM2) and the adaptive argument (B3) | working on ITSR, coverage or numerics |
| [proof-shared-budget.md](plans/proof-shared-budget.md) | the shared-budget accounting toward $c \le 2$, its proven part, what stays additive, and the provisional attack estimate | working on the research target |
| [proof-compositional.md](plans/proof-compositional.md) | the standard-model theorem T6-B and its generic bounds | working on the literature-shaped theorem |
| [stretch-b6.md](plans/stretch-b6.md) | B6 as a theorem over ideal BLAKE2 compressions | working on the hash-modelling step |
| [layout.md](plans/layout.md) | directory layout, Lake libraries, statements-first rule, axiom policy | creating files or modules |
| [roadblocks.md](plans/roadblocks.md) | how open statements are kept, and every roadblock, with what it blocks | adding or discharging an open statement |
| [lemmas.md](plans/lemmas.md) | the lemma stack: ENC, OTS, extraction, reductions, PROB, ROM lemmas, NUM, functional theorems | proving or citing a lemma |
| [lean-components.md](plans/lean-components.md) | the Lean components that need their own design | designing infrastructure |
| [rust-refinement.md](plans/rust-refinement.md) | test vectors, the Aeneas refinement of the verifier and signer, exhaustion, tool choice | working on the Rust bridge |
| [address-uniqueness.md](plans/address-uniqueness.md) | address checks A1 to A4 on the Rust signer | testing or proving Rust address code |
| [side-channels.md](plans/side-channels.md) | timing analysis of the signer | working on side channels |
| [milestones.md](plans/milestones.md) | order of work | planning |
| [open-items.md](plans/open-items.md) | open decisions and resolved questions | before starting a milestone |
| [deviations.md](plans/deviations.md) | where the implementation differs from the plan as first written, and why | reviewing the implementation against the plan |

## Working with the plan files

- **What to read.** Read this file, then the files the task names, then the files those list under "Read with". Each plan file starts with that line.
- **Where to make changes.** A change to the plan goes in the one file that owns the topic. Other files link to it rather than repeating it.
- **When the implementation deviates.** A deviation from the plan gets an entry in [deviations.md](plans/deviations.md), and the plan file that owns the topic is corrected in place to state the implementation.
- **When the notes change.** The notes' figure and table numbers can shift when figures or tables are added. [review-guide.md](plans/review-guide.md) cites them, so update it together with the notes.
