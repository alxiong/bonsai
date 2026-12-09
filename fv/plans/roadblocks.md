# Roadblocks and the pending register

Part of the [formal verification plan](../PLAN.md). Read with: the proof file the roadblock belongs to.

A roadblock is a statement that is open in the literature, has no Lean support, or may turn out false for Bonsai's design. Each one is isolated as a single statement. The rest of the proof uses it only through that statement, so it can be proven, replaced or weakened without touching anything else.

## Mechanism

`Pending.lean` holds one theorem per open statement, each proven by `sorry`. During development, the proofs of the finishes take the corresponding facts as hypotheses, collected in a structure:

```lean
structure Pending (mode : Mode) : Prop where
  r2  : ROM.HiddenFresh mode     -- RB-R2
  b3  : ROM.Coverage mode        -- RB-B3
  …

theorem direct_bound (mode : Mode) (hp : Pending mode) : Statements.Bound mode (c_direct mode) := …
```

For the direct finish the structure is `ROM.Pending mode b` in `ROM/Direct.lean`: one bound `b kind q qs` per kind of residual event of the extraction theorem (digit-hash collision, exhausted search, hidden chain value, honest FORS secrets, and the sibling preimage of regular keys). Its field `regularCollision` is proven (`ROM.prEvent_collisionWin_le`) and goes with the next change to that file. `ROM.direct_bound` is proven from it ([the assembly](proof-direct.md#the-assembly)).

Each finish uses only the fields it needs, so the register shows separately what blocks each finish. A release theorem is `direct_bound` applied to proven fields only, and it exists only once the fields it needs are proven. [CI](review-guide.md#ci) checks that no release theorem depends on `sorryAx`.

Before a field is discharged, its statement is checked against the corresponding statement in [Notes] or in the plan's proof files (`proof-*.md`). If a field turns out to be false or too costly, the design or the parameters change, the field's statement changes with them, and [Bonsai departures](review-guide.md#bonsai-departures) records the departure.

## Roadblocks

| ID | Statement | Why it is hard | Blocks | If it stalls |
| --- | --- | --- | --- | --- |
| RB-R2 | R2, hidden freshness | The signer computes chains and FORS leaves forward from hidden inputs, but the proof needs the revealed values sampled first and the hidden ones on demand. That is deferred sampling with consistency constraints, under adaptive signing queries. VCVio has the generic part: honest values as lazily drawn labels of a `CanonicalGraph` (`Relabel.lean`), deferred draws with an end fill (`Defer.lean`), undrawn cells that stay undrawn and are guessed with probability $1/\lvert R \rvert$ (`Undisclosed.lean`), and one potential for conflicts and target collisions at $2 \cdot \#\text{entries}/\lvert R \rvert$ (`JointPotential.lean`); key derivations are `HiddenSeed.lean`. What remains is Bonsai's graph with `pt_inj` from ENC2, the T calls moved to 20-byte labels, the signer as a program over label operations, and the disclosure argument: the hidden set depends on the signing history, and `CanonicalGraph.stays_undisclosed` takes a fixed set ([organization in Lean](proof-direct.md#organization-in-lean)). Proven, for both key modes: the three key hops on the run of the direct finish, by oblivious honest storage (`ROM.prEvent_keyQueried_le`: $q/2^{320}$; `ROM.prEvent_seedQueried_le` and `ROM.prEvent_prfQueried_le`: $q/2^{160} + q/2^{320}$; [the key hops](proof-direct.md#the-key-hops)), and the reduction of the two hidden-input kinds to queries of the adversary or of the final verification at an honest point with a hidden payload ([the hidden-input events](proof-direct.md#the-hidden-input-events)). Open: the two bounds `ROM.HiddenChainBound` (chain values below the digit) and `ROM.UnrevealedQueryBound` (unopened FORS secrets). The honest computations over cells addressed by name are proven, with their conformance to the specification and the cells that they read (`Bonsai/Cells.lean`, `Bonsai/CellReads.lean`). What remains is the game in which the cells are labels drawn by address, with deferred draws of the cells that the honest computations never read, and its comparison with `directRunQ`. | direct, shared budget | Follow VCVio's SLH-DSA instance (`NodeGraph.lean`, `HiddenCells.lean`, `HiddenUndrawn.lean`, `JointBound.lean`). Fall back to the compositional finish. |
| RB-B3 | [FORS coverage](proof-coverage.md): adaptive coverage, with PROB1, PROB3, PROB5 and NUM2 | The arithmetic bounds an average over signing histories. The game lets the adversary see the history, and coverage on an unlucky history can far exceed the average. Prequeries, cached replies and the two digest stages need care. The numeric margin is about 2.7 bits (regular) and 3.5 bits (custody). VCVio has the coverage combinatorics for one digest type (`KeyedHash/Covering.lean`, `ClassIndexedTape.lean`) and an SLH-DSA instance (`CoverageRun.lean`, `CoverageBound.lean`); NUM2 is proven with monotonicity (`coveredFraction_mono`). What remains is the statement in Bonsai's instrumented experiment: per query to D, the probability of coverage by the final history is at most `avgCoveredFraction` at the full budget ([organization in Lean](proof-direct.md#organization-in-lean)), with PROB5 for the two stages. | all | Lower the budget $B$ in spec section 5, or change the pruning masks. |
| RB-CLASS | the events of [the game sequence](proof-direct.md#the-game-sequence) at byte level | This is effort, not risk: three layers, eighteen FORS trees, WOTS+C and pruned paths. | all | Split per hop. |
| RB-L3P | L3P and its event | It has no literature, and the event is new. | all, regular mode | Keep it as an explicit assumption with its ROM bound. |
| RB-SIGN | signer refinement: the smallest qualifying counter and one signed node per one-time key ([refinement with Aeneas](rust-refinement.md#refinement-with-aeneas)) | Aeneas support for the signer's code (allocation, iterators). The verifier proof cannot cover it: verifiers accept the vector `second-counter-in-layer-0`. | assurance about shipped signatures | Address-log tests ([address uniqueness in the implementation](address-uniqueness.md)) until the refinement exists; A1 to A3 exist. |
| RB-R3 | R3 with history-dependent bounds, and R4 under one shared budget | It needs conditional probabilities over an adaptive history inside an oracle computation. | shared budget | The direct bound stands. |
| RB-T2 | T1, T2 | It needs the SM-UD hybrid over chain positions with two-stage adversaries. The [BDGHMS23] EasyCrypt proof is the template, with factor $w - 2$ and an abstract encoding. | compositional | Keep the published statement as a hypothesis. |
| RB-L7 | L7 | It is a T-openPRE argument. Its proof is [BHK+19] Claim 23, which is not in the papers folder. | compositional | Keep pending; obtain [BHK+19]. |
| RB-T8 | T8 | G shares type 0 and words (leaf, 0, 0) with chain step 0. D4 and D14 forbid a tweak in both the challenge and the collection oracle. | compositional | Restate the collection notions with tweak (role, address) and prove ENC4, or give G its own address type in the specification (changes the vectors). |
| RB-B4 | B4 | The sources give a quantum bound and a classical single-target bound. The classical multi-target bound is a lazy-sampling argument. | compositional | Not expected to stall. |
| RB-B5 | B5 | The sources give classical DSPR for one target. The multi-target bound with distinct tweaks needs an adaptation. | compositional | Not expected to stall classically. |
| RB-B6 | B6-C, stretch | The digit hash G is the one BLAKE2s call that spans two compressions. Its first block is digit label, S, address and the first 2 bytes of the signed node, so it is not covered by the single-block rule. The argument: at a given address the attacker controls only 16 bits of that block, so the honest chaining values after it form a small fixed set. That is plausible, but no source states it. It also needs the BLAKE2 compression function and its parameter block in Lean. | B6-C only | Keep the idealized B6. If the argument for G fails, give G a seed-block layout like F (a specification change), or move it to BLAKE2b. |
