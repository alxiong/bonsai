# Sources

Part of the [formal verification plan](../PLAN.md). Read with: the file that cites a source.

| Key | Reference | Used for |
| --- | --- | --- |
| [Notes] | `fv/sphincs-roadmap.typ` | The review guide: Figure 1, the assumptions (Table 1), the hops of T6 (Figure 5 and its table), the target counts (Table 2), Bonsai's changes (Table 4), the glossary |
| [VCVio] | `Verified-zkEVM/VCVio` (Apache-2.0) | Proof infrastructure. It provides:<ul><li>`OracleComp` and `simulateQ`;</li><li>caching, logging, counting and programming oracle handlers (`QueryImpl.withCaching`, `QueryImpl.withLogging`, `VCVio/OracleComp/QueryTracking/`).</li></ul>It also contains references for comparison:<ul><li>an SLH-DSA development (`HashSig/SLHDSA/`) with a classical-ROM SUF-CMA and EUF-CMA bound, FORS, hypertree and a byte-level SHAKE query model;</li><li>a variant with WOTS+C and FORS+C (`HashSig/SLHDSA/C13/`);</li><li>a reuse guide (`docs/design/slh-dsa-status-and-roadmap.md`).</li></ul> |
| [R3.1] | SPHINCS+ submission, specification v3.1, section 9 | ITSR and DM-SPR definitions, generic-attack bounds, security level (T7) |
| [HK22] | Hülsing and Kudinov, Recovering the tight security proof of SPHINCS+, ePrint 2022/346 | T1, T2, T6 (its Theorems 1, 2, 3), the SM-* notions, generic bounds, Theorem 9 |
| [BHK+19] | Bernstein, Hülsing, Kölbl, Niederhagen, Rijneveld and Schwabe, The SPHINCS+ signature framework, CCS 2019, ePrint 2019/1086 | FORS-secret bound (Claim 23), which L7 cites. It is not in the papers folder; the proof was read from the copy at sphincs.org (`sphincs+-paper.pdf`), and from the EasyCrypt proof `OpenPRE_From_TCR_DSPR_THF.eca` of `MM45/FV-SPHINCSPLUS-EC`, which has the reductions that `Roadmap.L7` uses. |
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
