# Game sequence and direct finish

Part of the [formal verification plan](../PLAN.md). Read with: [assumptions.md](assumptions.md), [proof-coverage.md](proof-coverage.md), [lemmas.md](lemmas.md).

## The game sequence

All finishes use the hops of T6 with the Bonsai hops inserted. For each hop, the table gives the event that loses the game. It also gives how that event is bounded in the direct finish and in the compositional finish.

| Hop | The game is lost if ... | Direct finish (ROM event) | Compositional finish |
| --- | --- | --- | --- |
| G−1 → G0 | SK.seed and SK.prf are no longer derived from K | a query keyed by K | A-PRF-K |
| G0 → G1 | secrets are no longer computed as F(A, SK.seed) | a query to F with input SK.seed | A-PRF-SEED |
| G1 → G2 | randomizers and derived siblings are uniform | a query keyed by SK.prf | A-PRF-MSG, A-PRF-SIB |
| G2 → G3 | the forgery's FORS part uses only revealed secrets | a query to D covered by revealed secrets ([FORS coverage](proof-coverage.md)) | A-ITSR |
| G3 → G3.1 | H collision in some tree (L3), or H output equal to a derived sibling (L3P) | an H query returning an honest node or sibling | A-TCR-H, A-PREU-H |
| G3.1 → G3.2 | $T_k$ collision in a FORS public key (L5 a) | a $T_k$ query returning an honest value | A-TCR-T18 |
| G3.2 → G3.3 | $T_{\mathit{len}}$ collision in a one-time public key (L4) | a $T_{\mathit{len}}$ query returning an honest value | A-TCR-T53 |
| G3.3 → G3.4 | F collision at a FORS leaf (L5 c) | an F query returning an honest leaf | A-TCR-F ($q_7$ part) |
| G3.4 → G4 | the forgery contains a WOTS+C forgery for one of fewer than $2^{33}$ instances | a digit-hash match, an F query returning an honest chain value, or a query for a hidden chain value (L1, CHAIN) | T8, then T2 |
| G4 | the forger reproduced an unrevealed FORS secret | a query for a hidden FORS secret, or one returning its leaf | L7: A-FORS-SK |

## Direct finish

The direct finish bounds each event of [the game sequence](#the-game-sequence) in the ROM against the full query budget, and adds the bounds. Every event is one of four kinds:

- **Collisions and second preimages at an honest point** (H, $T_k$, $T_{\mathit{len}}$, F at revealed values, the digit hash): at most $(q+1)/2^{160}$ per event class. Domain separation (R1, R5) makes each query relevant to at most one honest target.
- **Preimages of a value whose honest input is hidden:** chain values below the revealed digit, unopened FORS secrets, and the secrets behind SK.seed. These cost at most $2(q+1)/2^{160}$ per event class, because the adversary can find either the hidden input or another preimage. This step needs hidden freshness (R2): conditioned on the adversary's view, the hidden input is still a fresh random value.
- **Key guesses** (K, SK.seed, SK.prf): $q/2^{|key|}$.
- **FORS coverage:** [FORS coverage](proof-coverage.md).

The constant $c$ is the sum of the per-class constants. NUM3 computes it exactly, together with $c_0$ and $\eta$.

The direct finish needs neither T1, T2, L6 nor L7, nor the bounds B4 and B5. VCVio's SLH-DSA development proves a classical-ROM bound for a related scheme, and it is the reference for how these events are organized.
