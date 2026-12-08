# Formal verification plan

This plan describes a Lean 4 formalization of Bonsai (ZPQ-B2SB-160) and its connection to the Rust implementation. It has four parts:

1. An executable Lean specification that is the reference for every implementation and generates the test vectors.
2. Theorems about the specification's functions, with no cryptographic assumptions.
3. A security theorem: an explicit EU-CMA bound for Bonsai in the classical random oracle model (ROM), under explicitly stated assumptions. Custody mode comes first, then regular mode.
4. Refinement proofs: the Rust verifier computes exactly the specification's verifier, and the Rust signer keeps the invariants the security proof needs.

The companion notes `fv/sphincs-roadmap.typ` sketch the published SPHINCS+ proofs, with the tight proof of [HK22] as Figure 1. That figure, the hop table of T6 and the notes' Tables 1, 2 and 4 are the review guide for this work (section 3). Every security lemma corresponds to a node or a hop there, or to a listed Bonsai change.

**Notation.** This plan uses the notation of the notes:

- FIPS 205 parameter names: $h$, $d$, $k$, $w$, and also:
  - $h'_j$ for the height of the trees at layer $j$ (Bonsai's layers have heights 8, 8 and 16 from the bottom);
  - $a$ for the height of a FORS tree ($2^a$ leaves);
  - $\mathit{len}$ for the number of WOTS chains;
  - $T_{\mathit{len}}$ and $T_k$ for the public-key compressions.
- Lengths in bits: $n = 160$.
- Bonsai: $h = 32$, $d = 3$, $k = 18$, $a = 10$, $\mathit{len} = 53$, $w = 8$.
- Result IDs (D, O, L, T, B) and game hops (G0 to G4) are the notes'.

## 1. Goals and scope

### 1.1 First milestone

The first milestone has two results that do not depend on each other and are developed in parallel:

- **V (verifier).** A byte-for-byte refinement theorem: for all inputs, the Rust verifier returns exactly what the specification's verifier returns, and never panics or overflows (section 10.2).
- **S (security, custody mode).** A complete proof, with no pending items, that Bonsai's custody mode is EU-CMA secure in the classical ROM. The proof follows the game sequence of section 5.1 and finishes each event directly in the ROM (section 5.2). Its bound is whatever constant the proof actually establishes, computed exactly by NUM3.

Regular mode then extends S with pruning and randomizer grinding. Section 12 lists the milestones that follow.

### 1.2 Security level

**Cost model.** An adversary's cost is $q$, the number of distinct queries it makes to the BLAKE2 oracles. This count includes the hashes needed to verify its forgery. Signing queries are counted separately as $q_s$, and $q_s$ must not exceed the budget $B$ of the key mode (spec section 5):

- $B = 2^{21}$ for regular keys;
- $B = 2^{28}$ for custody keys.

**Definition.** A key mode has *security level $\lambda$* if, for every adversary with $q$ queries and $q_s \le B$ signing queries,

```math
\mathrm{Adv}^{\text{eu-cma}} \le c \cdot \frac{q + c_0}{2^{160}} + \eta, \qquad \lambda = 160 - \log_2 c,
```

where:

- $c$ and $c_0$ are explicit constants;
- $\eta \le 2^{-160}$ for all $q \le 2^{160}$. It collects the lower-order terms: guessing the 320-bit key K, collisions of the 512-bit stage I, and exhausted counter searches.

The specification calls Bonsai 160-bit secure, and `docs/security.md` sets the target as 160-bit classical preimage resistance. Milestone S makes this precise, with the $c$ that the proof reaches.

### 1.3 Research target: $c \le 2$

A sharper accounting may reach $c \le 2$, so $\lambda \ge 159$ (G160). It charges each oracle query once across all events, instead of charging every event against the full budget (section 5.3).

This is a research target, not a milestone. It depends on adaptive arguments that no source states for this construction. A generic-attack estimate suggests that the factor 2 cannot be removed (section 5.6), but that estimate is provisional.

The goal is classical. With $n = 160$, generic quantum search reaches about $2^{80}$ (`docs/security.md`), and quantum bounds are out of scope.

### 1.4 One game sequence, three ways to finish it

Every finish uses the game sequence of T6 (the hop table of the notes, with Bonsai's hops added) and the extraction lemmas of Figure 1. They differ in how the bad event of each hop is bounded:

| Finish | How each event is bounded | Expected $c$ | Status |
| --- | --- | --- | --- |
| Direct | In the ROM, each event against the full budget, then summed. | The sum of per-event constants, comparable to the compositional one. NUM3 computes it. | milestone S |
| Shared budget | In the ROM, all events together, each query charged once. | 2 | research target |
| Compositional | Through the standard-model theorem T6-B and the generic bounds B1 to B6, as Figure 1 draws it. | $\approx 2^{4.5}$ | optional |

The direct finish comes first because it avoids the hardest standard-model steps: the UD hybrid of T1 and T2, the DSPR argument of L6, and the FORS-secret bound L7, whose source is not in the papers folder. In the ROM, an unrevealed honest value is a fresh random value, and the events these steps handle become preimage events at a known point.

The compositional finish produces the theorem in the literature's shape. That shape is the one that would carry over to quantum statements.

### 1.5 Scope

In scope:

- Single-key EU-CMA security in the classical ROM, with every assumption an explicit hypothesis.
- Functional correctness of key generation, signing and verification in both key modes.
- Refinement of the Rust verifier (`src/verify.rs` and the code it calls).
- The signer invariants the security proof uses: the smallest qualifying counter, one signed node per one-time key, and distinct addresses.
- An algorithm-level leakage statement for the signer.

Out of scope:

- A FIPS 205 formalization. Bonsai changes the address encoding, the hash instantiation, the one-time signature, the message digest and the key derivation, so a FIPS 205 module would share little code with Bonsai.
- QROM proofs. Quantum bounds enter only as hypotheses that cite the literature.
- Multi-key security.
- Physical side channels (power, electromagnetic emission, fault injection).
- The Ledger firmware, including `rounds.S`. It is checked by vectors and emulator runs only.

## 2. Sources

| Key | Reference | Used for |
| --- | --- | --- |
| [Notes] | `fv/sphincs-roadmap.typ` | The review guide: Figure 1, the assumptions (Table 1), the hops of T6 (Figure 5 and its table), the target counts (Table 2), Bonsai's changes (Table 4), the glossary |
| [VCVio] | `Verified-zkEVM/VCVio` (Apache-2.0) | Proof infrastructure. It provides:<ul><li>`OracleComp` and `simulateQ`;</li><li>caching, logging, counting and programming oracle handlers (`QueryImpl.withCaching`, `QueryImpl.withLogging`, `VCVio/OracleComp/QueryTracking/`).</li></ul>It also contains references for comparison:<ul><li>an SLH-DSA development (`HashSig/SLHDSA/`) with a classical-ROM SUF-CMA and EUF-CMA bound, FORS, hypertree and a byte-level SHAKE query model;</li><li>a variant with WOTS+C and FORS+C (`HashSig/SLHDSA/C13/`);</li><li>a reuse guide (`docs/design/slh-dsa-status-and-roadmap.md`).</li></ul> |
| [R3.1] | SPHINCS+ submission, specification v3.1, section 9 | ITSR and DM-SPR definitions, generic-attack bounds, security level (T7) |
| [HK22] | Hülsing and Kudinov, Recovering the tight security proof of SPHINCS+, ePrint 2022/346 | T1, T2, T6 (its Theorems 1, 2, 3), the SM-* notions, generic bounds, Theorem 9 |
| [BHK+19] | Bernstein, Hülsing, Kölbl, Niederhagen, Rijneveld and Schwabe, The SPHINCS+ signature framework, CCS 2019, ePrint 2019/1086 | FORS-secret bound (Claim 23), which L7 cites. It is not in the papers folder. |
| [SPX+C] | Hülsing, Kudinov, Ronen and Yogev, SPHINCS+C (NIST fourth PQC conference, 2022) | WOTS+C: T8 (Theorems C.2, D.1, 5.2), S-TCR(Prop) (D14), Lemma E.4 |
| [BH19] | Bernstein and Hülsing, Decisional second-preimage resistance: when does SPR imply PRE?, ASIACRYPT 2019 | DSPR, L6 |
| [BDGHMS23] | Barbosa, Dupressoir, Grégoire, Hülsing, Meijers and Strub, Machine-checked security for XMSS as in RFC 8391 and SPHINCS+, CRYPTO 2023 | T3 to T5: the EasyCrypt template for T1 and T2, with factor $w - 2$ and an abstract encoding |
| [BLINCS] | `servil-software-factory/blincs-paper`, directory `lean/` (Apache-2.0) | Deterministic cut lemmas, WOTS+C antichain, exact-rational bound checks |
| [PR7] | Closed pull requests 5 and 7 in this repository, directory `fv/` | Byte-level model, `Coins` probability monad, FORS coverage, first-qualifying randomizer |

The plan uses VCVio for infrastructure and keeps Bonsai's own scheme definitions. Its SLH-DSA proofs are references: individual lemmas are reused where they fit. Even custody mode has Bonsai-specific parts that VCVio's SLH-DSA does not cover:

- the WOTS+C counter search;
- the two-stage digest;
- seed derivation;
- the byte-level hash domains.

The pilot of milestone 2 settles how much VCVio saves.

## 3. The roadmap as a review guide

### 3.1 Anchors

Autoformalization can go wrong silently: a lemma can be proven about the wrong object, or a hop can be bounded by a term that does not match the published argument. A reviewer checks the Lean statements against four anchors in [Notes]:

- **Figure 1:** the nodes and the edges, that is, which result is used to prove which.
- **The hop table of T6** (with Figure 5): the game sequence, and the event that each hop removes.
- **Table 2:** the target counts $q_1$ to $q_8$.
- **Table 1:** what each notion is responsible for (its "Protects" column). When a Bonsai bound differs from the SPHINCS+ one, or a new term appears, Table 1 is the reference for which event must absorb the difference.

Bonsai departs from SPHINCS+ in the ways listed in Table 4 of [Notes] and in section 3.3. A departure that is in neither is a finding: either the specification changed or the formalization is wrong.

The anchors guide review. CI gates on the theorem statements and their premises (section 3.5), not on the shape of the proofs.

### 3.2 Node map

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
| G−1 to G4 | the hops of T6 | G−1 added for key derivation | `Roadmap.Hops.*` | all |
| T1, T2 | WOTS-TW, one and $d$ instances | WOTS+C through T8 | `Roadmap.T1`, `Roadmap.T2` | compositional |
| T8 | WOTS+C adds one S-TCR(+C) term | digit hash G | `Roadmap.T8` | compositional |
| L6, L7 | PRE from SPR and DSPR; FORS secrets | same | `Roadmap.L6`, `Roadmap.L7` | compositional |
| T6 | SPHINCS+ EU-CMA | T6-B | `Roadmap.T6`, `Bonsai.T6B` | compositional |
| B1 to B5 | generic bounds | at $n = 160$; B1 also for S-TCR(+C) | `ROM.B1` to `ROM.B5` | compositional |
| B6 | THF from the hash | idealized: the declaration `Surface/Oracle.lean`; stretch: B6-C (section 4.4) | `Surface.Oracle`, later `ROM.B6C` | all |
| T7 | security level | the bound of each finish | `ROM.Direct`, `ROM.SharedBudget`, `ROM.T7B` | — |

### 3.3 Bonsai departures

Each row is a row of Table 4 of [Notes], with what it changes in the Lean development.

| Bonsai change | Node or hop | Lean consequence |
| --- | --- | --- |
| Seeds derived from K, mode, role and BLAKE2b(P) | new hop G−1 before G0 | a key-guess event (direct); PRF term A-PRF-K (compositional) |
| WOTS+C | T1 and T2 become T8 | L1 for the fixed-sum slice; a digit-hash event (direct); term A-STCR-G (compositional) |
| Smallest-counter rule | D2 (one query per address), D14 (DIST) | hypothesis on the signer; lemma OTS2; signer refinement (section 10.2) |
| Digit hash G shares type 0 and words (leaf, 0, 0) with chain step 0 | D4 (tweak-disjoint oracles) | none for the direct finish (different input bytes); roadblock RB-T8 for the compositional one |
| Two-stage digest D(I(·)), 212 bits | hop G2 → G3 (ITSR) | PROB5; term $q^2/2^{513}$ |
| Regular keys grind R until J is live | hops G1 → G2 and G2 → G3 | PROB1, PROB3 |
| Derived siblings (regular) | L3, L4 become L3P | a preimage event at a pruned address; terms A-PRF-SIB and A-PREU-H (compositional) |
| Heights 8, 8, 16 | Table 2 | counts only (section 3.4) |
| Budget $2^{21}$ / $2^{28}$ | B3 | $q_s$ in NUM2 |
| One public seed per key | O1 | hypothesis |
| Simple instantiation over BLAKE2, truncated | B6 | the declaration in `Surface/Oracle.lean` (section 4.2); stretch goal B6-C (section 4.4) |
| Exhausting a counter ends signing without a signature | game semantics | `sign` returns `none`; PROB2 bounds the probability; the refinement maps a Rust panic to `none` (section 10.2) |

### 3.4 Target counts

Table 2 of [Notes] gives the counts as functions of the parameters. `Roadmap.Counts` defines the same functions and proves them equal to the formulas of Table 2 for every parameter set, so they can also be checked at the parameters of SLH-DSA.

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

[HK22] states $q_7 < 2^{h+1}kt$ in Theorem 3 but uses $2^h kt$ in equation 10. `Roadmap.Counts` records the count that the Lean development actually achieves.

In the classical ROM with distinct tweaks, the bounds of the collision and preimage events do not depend on the counts. So the counts affect the reductions of the compositional finish and any quantum statement, but not the direct finish.

### 3.5 CI

**Gating checks:**

1. **Reviewed statements.** `fv/REVIEWED` records a hash of each file in `Surface/`. CI fails when a `Surface/` file changes and the record does not. Updating the record is the reviewer's sign-off on the new definitions and statements.
2. **Release theorems.** `Audit.lean` lists the release theorems: `verify_refines`, the custody security theorem and, later, the regular one. For each, CI checks three things:
   - its type is the corresponding definition in `Surface/Statements.lean`;
   - its premises are only the hypotheses of `Surface/SignerHyp.lean`;
   - `#print axioms` lists exactly `propext`, `Classical.choice` and `Quot.sound`, so no `sorryAx` and no `Lean.ofReduceBool`.
3. **No `sorry` outside `Pending.lean`.** A release theorem cannot depend on the register (check 2).
4. **ROM line.** The standard-model modules (`Roadmap/`, `Bonsai/`) import neither `Surface/Oracle.lean` nor `ROM/`.

**Theorems that act as sanity checks.** They are part of the build, so they gate like any proof:

- `Roadmap.Counts` equals the formulas of Table 2 for every parameter set;
- at [R3.1]'s example parameters ($a = 14$, $k = 22$, $h = 64$, $q_s = 2^{64}$), the ITSR bound evaluates to about $2^{-256.01}$, as in [Notes].

**Advisory report.** Every node of section 3.2 carries the attribute `@[roadmap "ID"]`. A command prints the dependency edges between tagged theorems, and CI shows them next to the edges of Figure 1 for the reviewer. Differences are expected, for example where the direct finish bypasses the red nodes, so this report does not fail the build.

## 4. Assumptions

### 4.1 The notions, for Bonsai

This is Table 1 of [Notes] instantiated for Bonsai, with the terms of section 3.3 added. The rows are definitions in `Surface/Notions.lean`, and they are the terms of T6-B (compositional finish). The direct finish uses only the oracle declaration (section 4.2) and the hypotheses on signers (section 4.3). In it, each row names the class of ROM event that plays the same role.

| ID | Notion ([Notes] def.) | Bonsai function | Protects | Targets | Source |
| --- | --- | --- | --- | --- | --- |
| A-PRF-K | PRF (D9) | BLAKE2b-512 keyed by K, key label | SK.seed and SK.prf | $q_K$ | new |
| A-PRF-SEED | PRF, key in message position | F(A, SK.seed), types 5 and 6 | one-time and FORS secrets | $q_1$ | [HK22] |
| A-PRF-MSG | PRF | BLAKE2b-512 keyed by SK.prf, message label | randomizer candidates | $q_s \cdot$ candidates | [HK22] |
| A-PRF-SIB | PRF | BLAKE2b-512 keyed by SK.prf, derived-sibling label | derived siblings | $q_{\text{sib}}$ | new |
| A-ITSR | ITSR (D10) | bits [0, 212) of D(I(·)); MAP with $h = 32$, $k = 18$, $a = 10$ | FORS coverage | $q_s$ | [R3.1] |
| A-UD-F | SM-UD (D7), times $w$ | F at chain steps | unrevealed chain values | $q_2$ | [HK22] |
| A-TCR-F | SM-TCR (D5) | F at chain steps and FORS leaves | chain and leaf collisions | $q_3 + q_7$ | [HK22] |
| A-PRE-F | SM-PRE (D6) | F at chain positions | chain values at signature positions | $q_2$ | [HK22] |
| A-TCR-H | SM-TCR | H, FORS and XMSS parents | Merkle collisions | $q_4$ | [HK22] |
| A-TCR-T18 | SM-TCR | $T_k$ over 18 FORS roots | FORS public keys | $q_5$ | [HK22] |
| A-TCR-T53 | SM-TCR | $T_{\mathit{len}}$ over 53 chain ends | one-time public keys | $q_6$ | [HK22] |
| A-FORS-SK | 3 × SM-TCR + SM-DSPR (D8) | F at FORS leaves | unopened FORS secrets | $q_8$ | [HK22] eq. 12, [BHK+19] Claim 23 |
| A-STCR-G | S-TCR(+C) (D14) | digit hash G; Prop = leading bit zero and digit sum 232 | digit-set matches | $q_G$ | [SPX+C] |
| A-PREU-H | SM-PRE with uniform targets | H at parents of derived siblings | paths through pruned subtrees | $q_{\text{sib}}$ | new |

The rows marked new have no counterpart in SPHINCS+ or SPHINCS+C.

Every notion is a definition (an advantage), never an `axiom`.

### 4.2 The random-oracle declaration

`Surface/Oracle.lean` is the only place where BLAKE2 is replaced by random oracles. It declares four independent oracles. Each oracle input is exactly the byte string that the specification hashes, and for the keyed oracles the key is part of the input:

- unkeyed BLAKE2s-256 truncated to 20 bytes;
- unkeyed BLAKE2b-512;
- BLAKE2b-512 keyed by 40 bytes;
- BLAKE2b-512 keyed by 20 bytes.

So an oracle point is a triple: (primitive, key where applicable, exact input bytes).

The file also says how the specification is run against them: the `Hashes` structure of section 6 instantiated with VCVio's caching oracle. This is a modelling choice, not a Lean axiom. The theorems below the ROM line are about the oracle experiment, and the claim that BLAKE2 behaves like these oracles (A-ROM) is stated in the file header.

This declaration is B6 in its idealized form. Milestone S and its regular-mode extension are proven against it. It hides the internal structure of BLAKE2. The step from the iterated hash to a per-role random oracle is a stretch goal (section 4.4).

### 4.3 Hypotheses on signers and game semantics

These enter as fields of a structure `Surface.SignerHyp`, not as cryptographic assumptions:

- Each signer uses the smallest qualifying counter (gives OTS2, D2's one query per address, and D14's DIST).
- The signing budget is $2^{21}$ for regular keys and $2^{28}$ for custody keys.
- Each key has its own public seed S (single-key statement, O1).

Exhausted searches are part of the game rather than a hypothesis. The specification (spec section 5) ends signing without a signature when a counter search is exhausted, so `Surface.Spec.sign` returns `none`. In the experiment, a signing query that returns `none` answers the adversary with failure. PROB2 bounds the probability of any such failure, which enters $\eta$.

### 4.4 Stretch goal: B6 as a theorem

The idealized B6 treats each BLAKE2 call as one random function, whatever the number of compressions it takes. For a 160-bit claim, that idealization needs justification. An iterated hash with a $c$-bit chaining state behaves like a random oracle only up to about $2^{c/2}$ queries, and $2^{128}$ for BLAKE2s-256 is below $2^{160}$. The specification's hash rule (spec section 3) is the design's answer to this:

- BLAKE2s-256 is used only where a call is one compression after the precomputed seed block (F and H).
- Calls over more blocks use BLAKE2b-512 (T over 18 and 53 nodes, the digest stages, and the keyed derivations).

None of this is checked by the security theorems against the idealized B6.

**The concrete B6 (B6-C).**

- **Model.** The four oracles of section 4.2 are replaced by two ideal compression functions: random functions of (chaining value, block, counter, flags) for BLAKE2s and BLAKE2b. Keyed BLAKE2b differs only in its parameter block.
- **Statement.** One lemma per role: the role, composed from compressions exactly as `Surface/Blake2.lean` composes them, is a random oracle up to a stated loss.
  - **F and H:** no loss. Each is one compression over a chaining value that does not depend on the input, and the map from input to block is injective (ENC3).
  - **T and the BLAKE2b stages:** a loss of about $q^2/2^{513}$.
  - **Digit hash G:** a separate argument (RB-B6).

With B6-C, the hash rule of spec section 3 becomes a checked hypothesis of the security theorem rather than a remark. This is the one place where the choice between BLAKE2s and BLAKE2b is verified.

B6-C starts only after the custody and regular theorems are proven against the idealized B6. It changes `Surface/Oracle.lean` and the proofs below the ROM line, and nothing above it.

## 5. The proof

### 5.1 The game sequence

All finishes use the hops of T6 with the Bonsai hops inserted. For each hop, the table gives the event that loses the game. It also gives how that event is bounded in the direct finish and in the compositional finish.

| Hop | The game is lost if ... | Direct finish (ROM event) | Compositional finish |
| --- | --- | --- | --- |
| G−1 → G0 | SK.seed and SK.prf are no longer derived from K | a query keyed by K | A-PRF-K |
| G0 → G1 | secrets are no longer computed as F(A, SK.seed) | a query to F with input SK.seed | A-PRF-SEED |
| G1 → G2 | randomizers and derived siblings are uniform | a query keyed by SK.prf | A-PRF-MSG, A-PRF-SIB |
| G2 → G3 | the forgery's FORS part uses only revealed secrets | a query to D covered by revealed secrets (section 5.4) | A-ITSR |
| G3 → G3.1 | H collision in some tree (L3), or H output equal to a derived sibling (L3P) | an H query returning an honest node or sibling | A-TCR-H, A-PREU-H |
| G3.1 → G3.2 | $T_k$ collision in a FORS public key (L5 a) | a $T_k$ query returning an honest value | A-TCR-T18 |
| G3.2 → G3.3 | $T_{\mathit{len}}$ collision in a one-time public key (L4) | a $T_{\mathit{len}}$ query returning an honest value | A-TCR-T53 |
| G3.3 → G3.4 | F collision at a FORS leaf (L5 c) | an F query returning an honest leaf | A-TCR-F ($q_7$ part) |
| G3.4 → G4 | the forgery contains a WOTS+C forgery for one of fewer than $2^{33}$ instances | a digit-hash match, an F query returning an honest chain value, or a query for a hidden chain value (L1, CHAIN) | T8, then T2 |
| G4 | the forger reproduced an unrevealed FORS secret | a query for a hidden FORS secret, or one returning its leaf | L7: A-FORS-SK |

### 5.2 Direct finish (milestone S)

The direct finish bounds each event of section 5.1 in the ROM against the full query budget, and adds the bounds. Every event is one of four kinds:

- **Collisions and second preimages at an honest point** (H, $T_k$, $T_{\mathit{len}}$, F at revealed values, the digit hash): at most $(q+1)/2^{160}$ per event class. Domain separation (R1, R5) makes each query relevant to at most one honest target.
- **Preimages of a value whose honest input is hidden:** chain values below the revealed digit, unopened FORS secrets, and the secrets behind SK.seed. These cost at most $2(q+1)/2^{160}$ per event class, because the adversary can find either the hidden input or another preimage. This step needs hidden freshness (R2): conditioned on the adversary's view, the hidden input is still a fresh random value.
- **Key guesses** (K, SK.seed, SK.prf): $q/2^{|key|}$.
- **FORS coverage:** section 5.4.

The constant $c$ is the sum of the per-class constants. NUM3 computes it exactly, together with $c_0$ and $\eta$.

The direct finish needs neither T1, T2, L6 nor L7, nor the bounds B4 and B5. VCVio's SLH-DSA development proves a classical-ROM bound for a related scheme, and it is the reference for how these events are organized.

### 5.3 Shared budget (research target)

The shared-budget finish bounds the union of all events of section 5.1 instead of their sum, charging each oracle query once:

- R1 and R5 map each query to at most one honest target, so one query can trigger at most one event.
- R3, the first-hit lemma, bounds the probability that some query triggers an event by the sum over queries of the expected conditional probability, given the history, that this query triggers one.
- R4 gives the per-query bounds:
  - up to $2 \cdot 2^{-160}$ at points with a hidden honest input;
  - $2^{-160}$ at other points;
  - for queries to D, the coverage bound of section 5.4 in expectation.

The result would be $c = 2$. The obligation is R3 and R4 under one shared budget, with the adaptive coverage argument of section 5.4 inside the same accounting.

### 5.4 FORS coverage: arithmetic and adaptivity

The coverage bound has two parts with different proofs.

**NUM2 (arithmetic).** In the ideal signing experiment, signatures land at independent uniform positions and indices. Consider a candidate position that $X$ signatures have reached. At most $X^{18}$ of the $2^{180}$ FORS index tuples are covered, so the covered fraction is at most $X^{18}/2^{180}$. Bounding $\mathbb{E}[X^{18}]$ through factorial moments and the corresponding Poisson moments gives about:

- $2^{-162.7}$ for regular keys at $2^{21}$ signatures, including the live-position factor $2^{-9}$;
- $2^{-163.5}$ for custody keys at $2^{28}$.

Both are below $2^{-160}$ and consistent with `docs/security.md`. NUM2 certifies this average: the expected fraction of covered digests in the ideal experiment is at most $2^{-160}$ at each budget.

**B3 with PROB1, PROB3 and PROB5 (adaptivity).** In Bonsai's game, the adversary sees each signing history before choosing its next queries. For a fixed history, the covered fraction can be far above its average. So the bound applies in expectation, not for every history. The proof obligation:

- After the hops G−1 to G2, signing positions are independent of the adversary's choices, because randomizers are fresh random values.
- Coverage is monotone in the history. So the conditional hit probability of a query to D is at most the covered fraction of the final history, whose expectation NUM2 bounds.
- Three cases need separate treatment:
  - queries to D made before the signature that reveals the covering secret;
  - cached oracle replies;
  - a query to D whose input later becomes a signing input, which requires having guessed the randomizer.
- Both digest stages I and D are covered (PROB5).
- Regular mode adds the first-qualifying randomizer (PROB1) and the live positions (PROB3).

The direct finish needs this obligation with the full budget. The shared-budget finish needs it inside R3.

### 5.5 Compositional finish (optional)

T6-B is T6 with the departures of section 3.3. Its statement is the sum of the right-hand column of section 5.1, as a per-adversary inequality: for every forger $\mathcal A$, explicit adversaries $\mathcal B_i = R_i(\mathcal A)$ exist with $\mathrm{Adv}(\mathcal A) \le \sum_i \mathrm{Adv}_i(\mathcal B_i) + \Pr[\text{I collision}] + \Pr[\text{exhaustion}]$, and with the challenge queries of each $\mathcal B_i$ bounded by its count.

T7-B (compositional) substitutes a generic bound for each term:

| Term | Generic bound | Classical status |
| --- | --- | --- |
| A-PRF-* | B2, key search | routine |
| A-ITSR | B3, with section 5.4 | as in the direct finish |
| A-UD-F | B4 | classical bound from lazy sampling (RB-B4) |
| A-TCR-*, A-STCR-G | B1 | routine |
| A-PRE-F, A-PREU-H | B5, PRE part | routine classically: $2(q+1)/2^n$ for the image of a uniform input |
| A-FORS-SK | B5, DSPR part, plus B1 | classical multi-target DSPR bound (RB-B5) |

With all terms at their classical values, $c \approx 2^{4.5}$ (NUM3).

### 5.6 Generic-attack estimate (provisional)

The image of a uniform input under a random function has on average two preimages, so inverting a revealed chain value one step costs about $2^{159}$ queries.

With one chain value inverted, a forger could sign a node of its own with that one-time key: a FORS public key or a subtree root it built itself. It needs a digit-hash output equal to a vector with one digit lowered and another raised. There are at most 52 such vectors, all with digit sum 232, so finding one costs about $2^{160}/52 \approx 2^{154.3}$ queries.

This suggests a cost of about $2^{159.1}$, and so that $c < 2$ is out of reach for 20-byte nodes. It is an estimate of two steps, not a worked-out forgery on a fresh message. It stays provisional until the whole attack, including the fresh-message step, is written down (section 13).

## 6. Project layout

The layout separates what a reviewer must read from what the checker verifies. Three kinds of file need human inspection:

- the specification;
- the definitions that the theorems talk about (games, notions, the oracle declaration);
- the statements of the theorems.

All of them live in `Surface/`, which contains no proofs and is guarded by `fv/REVIEWED` (section 3.5). Everything else is proof, and its correctness is the kernel's job.

```
fv/
  lakefile.toml
  REVIEWED                   -- hashes of the reviewed Surface/ files (section 3.5)
  roadmap.edges              -- Figure 1 edges plus section 3.3 departures (advisory report)
  Surface/                   -- the human-review surface: definitions and statements, no proofs
    Spec/                    -- executable Bonsai specification, generic in `Hashes m`
      Params.lean  Bytes.lean  Address.lean  Hash.lean  Digest.lean
      KeyGen.lean  Sign.lean  Verify.lean  Pruning.lean  Trace.lean
    Blake2.lean              -- RFC 7693 BLAKE2s and BLAKE2b, executable
    Games.lean               -- adversary type, query counting, the EU-CMA experiment
    Notions.lean             -- D4 to D14 as advantages; the rows of section 4.1
    Oracle.lean              -- the ROM declaration (section 4.2); the only file that introduces oracles
    SignerHyp.lean           -- section 4.3
    Statements.lean          -- release statements and the other headline statements, as `def … : Prop`
  Roadmap/                   -- standard-model proofs, parametric; must not import Oracle or ROM/
    Counts.lean              -- Table 2 (section 3.4)
    L1.lean L2.lean Chain.lean L3.lean L4.lean L5.lean Hops.lean
    T1.lean T2.lean T8.lean L6.lean L7.lean T6.lean   -- compositional finish
  Bonsai/                    -- Bonsai-specific standard-model proofs
    Enc.lean                 -- ENC1 to ENC4, OTS1, OTS2
    L1_wotsC.lean  L3P.lean  Prob.lean  Functional.lean  T6B.lean
  ROM/                       -- below the ROM line
    R.lean                   -- R1 to R5
    Coverage.lean            -- B3 and the adaptive argument of section 5.4
    Direct.lean              -- direct finish: the custody and regular release theorems
    SharedBudget.lean        -- research target
    B1.lean … B5.lean  T7B.lean   -- compositional finish
    B6C.lean                 -- stretch goal (section 4.4)
  Numerics/                  -- NUM1 to NUM3, certified evaluation
  Pending.lean               -- the pending register (section 7.1); the only file with sorry
  Audit.lean                 -- release theorems, axiom audit, the advisory roadmap report
  Vectors.lean               -- executable: writes kat.json
  Refinement/                -- separate Lake package pinned to the Aeneas toolchain
```

Lake libraries:

- `BonsaiSpec`: `Surface/Spec`, `Surface/Blake2.lean` and `Vectors.lean`. It imports only Std and is executable. A reviewer compares it with `docs/spec.md`.
- `BonsaiProofs`: everything else. It imports Mathlib and VCVio.

The specification is written once, generic in the hash. As in [PR7], the hash functions are a structure `Hashes (m : Type → Type)`:

- With `m = Id` and `Surface/Blake2.lean`, the specification runs and produces vectors.
- With `m` the oracle computation of `Surface/Oracle.lean`, the same definitions are the security experiment.

**Statements first.** Each release theorem is a `def` in `Surface/Statements.lean`, and the proof file proves `theorem custody_release : Statements.CustodyBound := …`. A reviewer reads the claim without opening a proof, and the claim cannot drift when the proof changes.

**Axiom policy.**

- `BonsaiProofs` contains no `axiom`.
- The only `sorry` is in `Pending.lean`.
- `Refinement/` contains exactly one axiom: the `blake2` crate equals `Surface/Blake2.lean`.

## 7. Roadblocks and the pending register

A roadblock is a statement that is open in the literature, has no Lean support, or may turn out false for Bonsai's design. Each one is isolated as a single statement. The rest of the proof uses it only through that statement, so it can be proven, replaced or weakened without touching anything else.

### 7.1 Mechanism

`Pending.lean` holds one theorem per open statement, each proven by `sorry`. During development, the proofs of the finishes take the corresponding facts as hypotheses, collected in a structure:

```lean
structure Pending (mode : Mode) : Prop where
  r2  : ROM.HiddenFresh mode     -- RB-R2
  b3  : ROM.Coverage mode        -- RB-B3
  …

theorem direct_bound (mode : Mode) (hp : Pending mode) : Statements.Bound mode (c_direct mode) := …
```

Each finish uses only the fields it needs, so the register shows separately what blocks each finish. A release theorem is `direct_bound` applied to proven fields only, and it exists only once the fields it needs are proven. Section 3.5 checks that no release theorem depends on `sorryAx`.

Before a field is discharged, its statement is checked against the corresponding statement in [Notes] or section 5. If a field turns out to be false or too costly, the design or the parameters change, the field's statement changes with them, and section 3.3 records the departure.

### 7.2 Roadblocks

| ID | Statement | Why it is hard | Blocks | If it stalls |
| --- | --- | --- | --- | --- |
| RB-R2 | R2, hidden freshness | The signer computes chains and FORS leaves forward from hidden inputs, but the proof needs the revealed values sampled first and the hidden ones on demand. That is deferred sampling with consistency constraints, under adaptive signing queries. | direct, shared budget | Study how VCVio's SLH-DSA proof treats unrevealed secrets. Fall back to the compositional finish. |
| RB-B3 | Section 5.4: adaptive coverage, with PROB1, PROB3, PROB5 and NUM2 | The arithmetic bounds an average over signing histories. The game lets the adversary see the history, and coverage on an unlucky history can far exceed the average. Prequeries, cached replies and the two digest stages need care. The numeric margin is about 2.7 bits (regular) and 3.5 bits (custody). | all | Lower the budget $B$ in spec section 5, or change the pruning masks. |
| RB-CLASS | the events of section 5.1 at byte level | This is effort, not risk: three layers, eighteen FORS trees, WOTS+C and pruned paths. | all | Split per hop. |
| RB-L3P | L3P and its event | It has no literature, and the event is new. | all, regular mode | Keep it as an explicit assumption with its ROM bound. |
| RB-SIGN | signer refinement: the smallest qualifying counter and one signed node per one-time key (section 10.2) | Aeneas support for the signer's code (allocation, iterators). The verifier proof cannot cover it: verifiers accept the vector `second-counter-in-layer-0`. | assurance about shipped signatures | Address-log tests (section 10.3) until the refinement exists. |
| RB-R3 | R3 with history-dependent bounds, and R4 under one shared budget | It needs conditional probabilities over an adaptive history inside an oracle computation. | shared budget | The direct bound stands. |
| RB-T2 | T1, T2 | It needs the SM-UD hybrid over chain positions with two-stage adversaries. The [BDGHMS23] EasyCrypt proof is the template, with factor $w - 2$ and an abstract encoding. | compositional | Keep the published statement as a hypothesis. |
| RB-L7 | L7 | It is a T-openPRE argument. Its proof is [BHK+19] Claim 23, which is not in the papers folder. | compositional | Keep pending; obtain [BHK+19]. |
| RB-T8 | T8 | G shares type 0 and words (leaf, 0, 0) with chain step 0. D4 and D14 forbid a tweak in both the challenge and the collection oracle. | compositional | Restate the collection notions with tweak (role, address) and prove ENC4, or give G its own address type in the specification (changes the vectors). |
| RB-B4 | B4 | The sources give a quantum bound and a classical single-target bound. The classical multi-target bound is a lazy-sampling argument. | compositional | Not expected to stall. |
| RB-B5 | B5 | The sources give classical DSPR for one target. The multi-target bound with distinct tweaks needs an adaptation. | compositional | Not expected to stall classically. |
| RB-B6 | B6-C, stretch | The digit hash G is the one BLAKE2s call that spans two compressions. Its first block is digit label, S, address and the first 2 bytes of the signed node, so it is not covered by the single-block rule. The argument: at a given address the attacker controls only 16 bits of that block, so the honest chaining values after it form a small fixed set. That is plausible, but no source states it. It also needs the BLAKE2 compression function and its parameter block in Lean. | B6-C only | Keep the idealized B6. If the argument for G fails, give G a seed-block layout like F (a specification change), or move it to BLAKE2b. |

## 8. Lemma stack

### 8.1 Encodings and one-time use (Bonsai, no probability)

| ID | Statement | Feeds |
| --- | --- | --- |
| ENC1 | The 22-byte address encoding is injective on valid (layer, tree, type, a, b, c). | O1, D4 |
| ENC2 | In the single-key game, the oracle points (section 4.2) of distinct honest calls are distinct, except for one case: the digit hash evaluates many counters under one address. Each counter is a different point. Across roles, the input lengths or the leading bytes differ. The digest stage I and the hash T share the unkeyed BLAKE2b oracle and could coincide only if S equals the message label: probability $2^{-160}$ for uniform S, counted in $\eta$. The overlap across keys described in spec section 3 is outside the single-key game. | R1, R5 |
| ENC3 | Block facts: the padded seed is one nonfinal block; address plus two nodes is 62 ≤ 64 bytes; the D input is exactly 128 bytes; the cached seed-block state equals the one-shot hash. | refinement, B6-C |
| ENC4 | F, H, $T_{\mathit{len}}$, $T_k$ and G form a collection when the tweak is (role, address), and every honest call within one key uses a distinct tweak. | D4, RB-T8 |
| OTS1 | The node that the one-time key at (layer, tree, leaf) signs depends only on the key and the position: the FORS public key, or the root of the tree below. | D2, RB-SIGN |
| OTS2 | With the smallest-counter search, each one-time key releases one digit set, and each digit-hash address releases one counter. | D2, D14, RB-SIGN |

### 8.2 Extraction (no probability)

| ID | Statement | Origin |
| --- | --- | --- |
| L1 | For an encoding with the antichain property, distinct messages give a strictly smaller digit somewhere. Bonsai instance: distinct vectors with sum 232 are incomparable. | [BLINCS] `wotsC_antichain`, generalized to (53, 8, 232) |
| L2 | Chain composition. | [BDGHMS23] |
| CHAIN | A forged value at step $a^* < a$ that reaches the honest end either collides under F at some step, or equals the honest value at step $a^*$. | [HK22], Figure 4 of [Notes] |
| L3 | Two Merkle paths with the same index and root: the leaves are equal, or H collides on the path. | [BLINCS] `merkle_same_root_imp_eq_or_coll`, plus addresses |
| L3P | A forged path through a pruned region collides under H above the derived sibling, or produces the derived sibling's value under H at that sibling's own address. | new |
| L4 | Hypertree composition by induction over the list of layer heights. | [BLINCS] `hypertree_3layer_cut`, generalized |
| L5 | FORS extraction: a $T_k$ collision, an H collision, an F collision at a leaf, a forged secret equal to an unopened honest secret, or all indices already opened. | [BLINCS] `fors_forest_cut`, plus addresses |

### 8.3 Reductions (standard model, compositional finish)

T1, T2, T8, L6, L7, T6 and T6-B, as in section 5.5. Each comes with its count lemma from `Roadmap.Counts`.

### 8.4 Probability lemmas (Bonsai)

| ID | Statement | Origin |
| --- | --- | --- |
| PROB1 | Rejection sampling. The first qualifying element of an i.i.d. uniform sequence is uniform on the qualifying set and independent of the number of rejections. This covers the regular randomizer, the WOTS+C counters, and the leakage statement of section 11. | [PR7] `SignerGrinding`, generalized |
| PROB2 | Exhausted searches: $(1 - p)^{2^{32}}$ per search, with a union bound over searches. This is the probability that `sign` returns `none` (section 4.3). | new |
| PROB3 | ITSR-live: a regular signer reveals FORS secrets only at the $2^{23}$ live positions; a forgery at a non-live position has no revealed secrets. | [PR7] `IndependentViews`, `Coverage` |
| PROB4 | WOTS+C acceptance: $p = \tfrac12 \lvert S_{53,8,232} \rvert / 8^{53}$, with $\lvert S \rvert$ computed exactly. | [BLINCS] `wotsSliceCard`, generalized to base 8 |
| PROB5 | Two-stage digest: coverage for $D \circ I$ is at most coverage for a random function with 212 output bits, plus $q^2/2^{513}$. | new |
| PROB6 | Game-hop and union-bound algebra. | [BLINCS] `StandardModel`, VCVio |

### 8.5 Below the ROM line

| ID | Statement |
| --- | --- |
| R1 | Each oracle point (primitive, key, exact bytes) decodes to at most one (role, address, payload). |
| R2 | Hidden freshness (RB-R2). |
| R3 | First hit with history-dependent bounds: $\Pr[\text{some hit}] \le \sum_i \mathbb{E}\left[\Pr[\text{hit}_i \mid \text{history}]\right]$ (RB-R3). |
| R4 | Per-query hit bounds: $2 \cdot 2^{-160}$ at points with a hidden honest input, $2^{-160}$ elsewhere, and the coverage bound in expectation for queries to D. |
| R5 | In the single-key game, each relevant query maps to at most one honest target (from ENC2, OTS1, OTS2 and the single-seed hypothesis). |
| B3 | Coverage in Bonsai's adaptive game is bounded by the average of NUM2 (section 5.4). |
| B1, B2, B4, B5 | Generic bounds for the compositional finish: SM-TCR and S-TCR(+C), $(q+1)/2^n$ under DIST; key search; SM-UD; SM-PRE ($2(q+1)/2^n$) and multi-target SM-DSPR, all classical. |
| B6-C | Stretch: each role, composed from ideal BLAKE2 compressions, is a random oracle up to the loss of section 4.4. |

### 8.6 Concrete bounds

| ID | Statement | Origin |
| --- | --- | --- |
| NUM1 | Exact WOTS+C acceptance probability, and the expected trials per layer (spec: about 4,141). | new |
| NUM2 | In the ideal signing experiment, the expected fraction of digests covered by revealed secrets is at most $2^{-160}$ at $2^{21}$ signatures (regular, with live positions) and at $2^{28}$ (custody). Method: $X^{18}/2^{180}$ per position, factorial moments, Poisson comparison (section 5.4). | [PR7] `Statement.lean`, ported |
| NUM3 | The constants $c$, $c_0$ and $\eta$ of each finish, for both modes. | new |

### 8.7 Functional theorems

These cover the specification's functions and need no cryptographic assumptions.

- Completeness in both modes: `sign sk m = some σ → verify pk m σ = true`.
- Signing is deterministic.
- The verifier does not depend on the key mode.
- Sizes and layout:
  - $7812 = 20 + 18 \cdot 220 + 3 \cdot 1064 + 32 \cdot 20$;
  - the offset table of spec section 7;
  - $139 = 53 \cdot 7 - 232$ chain steps per layer.
- Pruning: `J &&& 0xFE008080 = 0` holds exactly when the leaf is in the live slice at every layer, and $2^{23}$ positions are live.

## 9. Lean components that are not routine

1. **Oracle infrastructure from VCVio.** Caching, logging and counting handlers, and the program logic for game hops. Whether VCVio has a generic identical-until-bad lemma is not yet confirmed (section 13). If it does not, it is the first lemma to write.
2. **Decoder for domain separation (ENC2, R1).** `decode : Bytes → Option Call` with `decode (encode c) = some c` for every role. Injectivity across roles follows without pairwise case analysis.
3. **Ghost-instrumented games.** Events refer to honest values and to whether each one is hidden. The games run the specification with a logging handler that records this information. A projection lemma shows that the log does not change the distribution of outputs.
4. **Hidden freshness (R2).** Program equivalences that swap independent samplings, and an up-to-bad lemma. Game hops are stated as $\Pr[G_i] \le \Pr[G_{i+1}] + \varepsilon$, because subtraction in `ENNReal` is truncated.
5. **Adaptive coverage (B3).** An expectation over histories inside an oracle computation, with monotonicity of coverage in the history.
6. **Extraction over traces.** `Surface/Spec/Trace.lean` returns every oracle call of a verification. The extraction lemmas compare the forged trace with the honest one and find the first divergence below the root.
7. **Certified numerics (NUM2, NUM3).**
   - **ITSR:** factorial-moment bounds and their Poisson counterparts as exact rationals, finished by `norm_num`. Powers like $(1 - 2^{-23})^{2^{21}}$ are bounded analytically, not expanded.
   - **Slice cardinality:** $\lvert S_{53,8,232} \rvert$ is an exact dynamic program over GMP-backed `Nat`, checked by kernel reduction.
8. **Trusted base of decision procedures.** `native_decide` and `bv_decide` add `Lean.ofReduceBool` to a theorem's axioms. The release check of section 3.5 rejects them in a release theorem's dependencies. The BLAKE2 RFC vectors run by `#eval` and are not proofs.
9. **Compositional finish only.**
   - two-stage adversaries whose first stage commits to tweaks;
   - hybrid arguments indexed by chain position;
   - reductions as adversary transformers, with lemmas on their query counts.
10. **Roadmap report.** An attribute `@[roadmap "ID"]` and a command that walks the constants used by each tagged proof until it reaches other tagged constants, and prints the edges (advisory, section 3.5).

## 10. Connection to the Rust implementation

### 10.1 Test vectors

`Vectors.lean` generates `vectors/kat.json` from the executable specification:

- every honest case of both modes;
- rejection cases labeled with the first check that fails:
  - wrong lengths;
  - leading bit set, or wrong digit sum, in each layer;
  - a change in each signature field: R, each FORS secret, each path node, each counter, each chain value;
  - wrong message or wrong key;
- the accepted case `second-counter-in-layer-0`.

The Lean specification, the Python implementation and the Rust implementation must agree on every case. Optionally, `@[export]` makes Lean's `verify` callable from C, which a `cargo-fuzz` harness can use as a differential oracle.

### 10.2 Refinement with Aeneas

Charon extracts the MIR of the crate. Aeneas translates it into pure Lean functions that return `ok v`, `fail` (panic or overflow) or `div`. Machine integers keep their widths, loops become recursive functions, and mutable borrows become pure functions.

**Verifier (milestone V).** The release statement, in `Surface/Statements.lean`, is:

```lean
theorem verify_refines (pk m sig) :
  bonsai.verify.verify pk m sig = .ok (Surface.Spec.verify pk m sig)
```

This equation holds for all inputs and also proves that the verifier never panics or overflows. It is proven compositionally with one `@[progress]` lemma per function.

Prerequisites:

- The specification is frozen.
- The verifier code is in a form Aeneas accepts: plain indexed loops in place of `array::from_fn`, `zip` and `chunks_exact_mut`, and no closure argument to `fold_path`.
- The `blake2` crate is opaque. The one axiom of `Refinement/` states that its one-shot and incremental use equal `Surface/Blake2.lean`. ENC3 discharges the incremental form.

The trusted base is:

- the Lean kernel;
- Charon and Aeneas;
- rustc and LLVM;
- the `blake2` axiom (backed by the RFC 7693 vectors);
- the agreement of `Surface/Spec` with `docs/spec.md` (backed by review and the Python implementation).

**Signer invariants (RB-SIGN).** Verifiers accept any qualifying counter. They accept the vector `second-counter-in-layer-0`, so a perfect verifier proof says nothing about the smallest-counter rule. The signer obligations, in order:

1. In Lean: OTS1 and OTS2 for `Surface.Spec.sign` (milestone 3).
2. In Rust: the counter search returns the smallest qualifying counter, and each one-time key's signed node is computed as in OTS1. These are refinement lemmas for the counter-search and node-computation functions, which are small and fixed-size.
3. The full signer, including `sum_of_digits` (masks and popcount) equal to the digit sum of `digits_from_words`, and determinism.

**Exhaustion.** The specification's `sign` returns `none` when a counter search is exhausted (section 4.3). The Rust signer panics instead: `unreachable!("randomizer counter exhausted")` and `.expect("one-time counter exhausted")` in `src/sign.rs`. The signer refinement statement says this exactly:

- Rust returns σ if and only if the specification returns `some σ`;
- Rust panics if and only if the specification returns `none`.

### 10.3 Address uniqueness in the implementation

The security proof rests on address uniqueness: within one key, every hash call uses its own tweak (D4, O1). In the specification this is ENC1, ENC2, ENC4 and R5. In the implementation it holds only if the Rust code builds the addresses the specification builds. Three facts decide how much assurance each part of the code needs:

- **Verifier addresses are proven.** The refinement theorem of section 10.2 covers every address the verifier computes, for all inputs.
- **The vectors cover the signer only partly.** An honest signer that computes a wrong address at a verified position produces a signature that fails verification, so the vectors catch it. But only at the positions, layers and indices the vectors happen to use.
- **Some addresses are never verified.** The verifier never recomputes three kinds of address:
  - secret derivation (types 5 and 6);
  - derived siblings;
  - tree nodes off the authentication path.

  A signer bug that gives two FORS secrets the same address produces valid signatures that reuse secrets, and no verifier or vector can detect it. For example, an error in `first + leaf` in `fors_secret` in `src/sign.rs`.

So the signer and key generation need their own checks. Until the signer refinement of section 10.2 exists, these are the checks:

| ID | Check | What it establishes | Tool |
| --- | --- | --- | --- |
| A1 | Injectivity of each address helper on the fields it encodes:<ul><li>`Position::address` on (layer, tree, kind, words);</li><li>`tree_node` on (layer, tree, height, index), since it ignores the leaf;</li><li>`fors_node` on (layer, tree, leaf, height, index);</li><li>`Position::new` on (layer, index), as a round trip.</li></ul> | ENC1 for the Rust encoder, for all inputs | Kani: two symbolic inputs that agree outside the encoded fields; equal outputs imply equal encoded fields. The functions are straight-line, so the proof is exhaustive. |
| A2 | An address log. Behind a test-only feature, every call to F, H, T, the digit hash and keyed BLAKE2b records (oracle, address, payload). A test runs key generation and many signatures and checks four invariants. | R5, OTS1, OTS2 and ENC2 on every call of the run, including secret derivation and derived siblings | Rust test; regular mode by default, custody as an ignored long test |
| A3 | Position coverage. A test-only entry point signs at a chosen position, and A2 runs at the edge cases: J = 0, J = 2^32 − 1, bit 31 set (custody), each pruning boundary, the first and last leaf of every layer and FORS tree. | A2 at the indices where shift and mask bugs appear | proptest over positions and messages |
| A4 | Differential address log. The log of A2 is compared, call by call, with the log that `Surface/Spec/Trace.lean` produces for the same key and message, and before that with the Python implementation. | the Rust signer's calls equal the specification's on every sampled run, so ENC4 transfers to them | proptest, or cargo-fuzz over (seed, message) |

The four invariants of A2:

- **One payload per point.** For F, H and T, a repeated (oracle, address) always carries the same payload. Recomputing a node is allowed; reusing an address for a different input is not.
- **One signed node per one-time key.** For the digit hash, each address carries one signed node across all signatures. Only the counter varies.
- **One counter per one-time key.** Each address releases one counter across all signatures.
- **One length per role.** Each role has its own input length, and the lengths of different roles differ: 106 bytes for F, 86 for the digit hash, 126 for H.

A2 and A3 need only the Rust crate. A4 needs the Lean trace, or a log-emitting mode of the Python implementation.

### 10.4 Alternatives

| Tool | Specification language | Result | Fit | Decision |
| --- | --- | --- | --- | --- |
| Aeneas | Lean | Lean model of MIR equal to the specification, for all inputs | safe, `no_std`, fixed-size verifier; used for SymCrypt ML-KEM and SHA-3 | primary |
| hax | F* (stable); Lean (experimental; the recommended Lean backend runs Charon and Aeneas) | same as Aeneas, or F* refinement | its Lean path is Aeneas; its F* path needs a second prover and a second specification | not used |
| Verus | Verus (Rust syntax), SMT | panic freedom, functional contracts | fast iteration, but the specification lives outside Lean | not used |
| SAW with crucible-mir | Cryptol | bit-precise equivalence for fixed sizes | suits fixed-length inputs; needs a Cryptol specification | not used |
| Kani | Rust harnesses | bounded model checking: panic freedom, bounded equivalence | cheap; no Lean link | complement, now |

Kani covers panic freedom of small functions such as `hash::bits` until the Aeneas proof lands. The Ledger firmware is covered only by vectors and emulator runs.

## 11. Side channels

The verifier processes only public data: public key, message and signature. Only the signer needs timing analysis.

- **Algorithm level (Lean).** Run the specification in a trace monad that records hash calls, branch decisions and memory indices. Prove that the trace of `sign` depends only on the signature and the number of rejected randomizer candidates. PROB1 shows that in the random-oracle experiment the rejection count is independent of the accepted randomizer.
- **Implementation level.**
  - Run the signer under valgrind memcheck in CI with the secret key bytes marked undefined.
  - Add dudect-style statistical tests.
  - Lean and Aeneas models remove timing, so this level needs separate tools.
- **Not covered.** Power analysis and fault injection on the device (see `docs/security.md`), and zeroization (`tests/zeroize.rs`).

## 12. Milestones

1. **Specification.** `Surface/Spec` and `Surface/Blake2.lean`, reproducing every case in `vectors/kat.json`.
2. **Surface and pilot.**
   - The rest of `Surface/` (games, notions, oracle declaration, signer hypotheses, statements) and the CI gates of section 3.5.
   - A pilot: one custody game hop, for example G3 → G3.1 (an H collision through L3), formalized with VCVio's oracle handlers and game-hop lemmas. The pilot decides how much of VCVio and its SLH-DSA development to reuse.
3. **First milestone, in two parallel tracks.**
   - **V:** the Aeneas refinement `verify_refines`, after the parameter block is final, with Kani harnesses until then.
   - **S:** the custody security theorem by the direct finish. In order:
     - the deterministic layer: ENC1 to ENC3, OTS1, OTS2, L1, L2, CHAIN, L3 to L5, `Roadmap.Counts`, section 8.7, NUM1;
     - R1, R2 and R5;
     - the coverage argument: B3 with PROB5, and NUM2;
     - PROB2;
     - the per-event bounds of section 5.2;
     - NUM3, giving the release theorem with its explicit $c$.
4. **Signer invariants.** RB-SIGN steps 1 and 2: the smallest-counter search and the signed node in Rust, with the exhaustion semantics of section 10.2. Step 1 is part of milestone 3.
5. **Regular mode.** L3P, PROB1, PROB3 and the regular numerics, giving the regular release theorem.
6. **Research target.** The shared-budget accounting (R3, R4) toward $c \le 2$.
7. **Compositional finish (optional).** T1, T2, T8, L6, L7 (RB-T2, RB-L7, RB-T8), B1, B2, B4, B5, T6-B and the compositional NUM3.
8. **Full signer refinement.** RB-SIGN step 3.
9. **Stretch.** B6-C (section 4.4), after milestones 3 and 5.

## 13. Open items

- Confirm whether VCVio has a generic identical-until-bad lemma (`VCVio/ProgramLogic` and `VCVio/CryptoFoundations` were not inspected).
- Work out the attack of section 5.6 end to end, including the fresh-message step and the count of neighbouring digit vectors with leading bit zero, before stating that $c = 2$ is optimal.
- Decide how the specification's "160-bit" claim reads once milestone S fixes $c$, and record it in `docs/security.md`.
- Obtain [BHK+19] for Claim 23 (RB-L7), if the compositional finish is pursued.
- Decide RB-T8, if the compositional finish is pursued: restate the collection notions, or give the digit hash its own address type.
- RB-B6: write down the two-block argument for the digit hash before B6-C starts. If it needs a specification change, it is cheaper to make before the parameter block is frozen.
- Aeneas support for closures and iterators, in the verifier and in the signer's counter search: check the current release before refactoring.
- Choose the Lean toolchain together with the Aeneas and VCVio versions, or keep `Refinement/` as a separate package.

Resolved:

- [HK22] theorem numbers, checked against ePrint 2022/346:
  - WOTS-TW: Theorems 1 and 2;
  - SPHINCS+: Theorem 3;
  - FORS-secret term: equation 12;
  - DM-PRE from DM-DSPR and DM-SPR: Theorem 9;
  - quantum generic bounds: Table 1.
- The factor 3 of A-FORS-SK comes from [HK22] equation 12, which cites [BHK+19] Claim 23. [HK22] Theorem 9 is the keyed-hash analogue.
- Exhaustion semantics: the specification ends signing without a signature (spec section 5), the Lean `sign` returns `none`, and the Rust signer panics. Section 10.2 states the refinement.
