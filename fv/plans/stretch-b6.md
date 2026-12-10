# Stretch goal: B6 as a theorem

Part of the [formal verification plan](../PLAN.md). Read with: [assumptions.md](assumptions.md) (the oracle declaration), [roadblocks.md](roadblocks.md) (RB-B6).

The idealized B6 treats each BLAKE2 call as one random function, whatever the number of compressions it takes. For a 160-bit claim, that idealization needs justification. An iterated hash with a $c$-bit chaining state behaves like a random oracle only up to about $2^{c/2}$ queries, and $2^{128}$ for BLAKE2s-256 is below $2^{160}$. The specification's hash rule (spec section 3) is the design's answer to this:

- BLAKE2s-256 is used only where a call is one compression after the precomputed seed block (F and H).
- Calls over more blocks use BLAKE2b-512 (T over 18 and 53 nodes, the digest stages, and the keyed derivations).

The digit hash G is the exception: a BLAKE2s-256 call of two compressions whose first block is not the seed block. [The digit hash G](#the-digit-hash-g-rb-b6) shows that it needs no change.

## The concrete B6 (B6-C)

- **Model.** The four oracles of [the random-oracle declaration](assumptions.md#the-random-oracle-declaration) are replaced by two ideal compression functions: random functions of (chaining value, message block, counter, final flag) for BLAKE2s and BLAKE2b. The counter is the $2w$-bit offset counter of RFC 7693 section 3.2, which is the byte offset modulo $2^{2w}$. Every call starts from the initial state of `Surface/Blake2.lean` (`initState`: the IV with the parameter block folded into `h[0]`), so keyed BLAKE2b differs from unkeyed BLAKE2b only in its parameter block and its first block. The hash of a call is the chain of compressions of `Surface/Blake2.lean` (`blocks`, `compressBlocks`) with each compression a query to the ideal function.
- **Statement.** One lemma per role: the role, composed from compressions exactly as `Surface/Blake2.lean` composes them, is a random oracle up to a stated loss.
  - **F and H:** no loss. Each is one compression over a chaining value that does not depend on the input, and the map from input to block is injective (ENC3).
  - **D:** no loss. Its input is exactly 128 bytes, one final BLAKE2b block over the initial state.
  - **G:** a loss of $N_S (N_S - 1)/2^{257} < 2^{-160}$, independent of the number of queries ([the digit hash G](#the-digit-hash-g-rb-b6)).
  - **T and the other BLAKE2b stages:** a loss of at most $(q_b^2 + 2 q_b)/2^{512}$, for $q_b$ BLAKE2b compressions in the run ([BLAKE2b](#blake2b)).
- **Transfer.** The release bound holds in the compression experiment with these losses added ([the transfer](#the-transfer)).

With B6-C, the hash rule of spec section 3 becomes a checked hypothesis of the security theorem rather than a remark. This is the one place where the choice between BLAKE2s and BLAKE2b is verified.

## The simulator

The per-role lemmas and the transfer share one construction. A simulator answers the compression queries of an adversary with the four random oracles of the idealized B6 and randomness of its own:

- a final compression whose chaining value is the end of a known chain of compressions from an initial state, and whose block and counter are those of a message, is answered with the random oracle at that message (**rerouted**). The 20-byte answer of the BLAKE2s oracle is completed with 12 bytes of the simulator's own randomness;
- every other query is answered with the simulator's own lazily sampled randomness.

The simulation is exact as long as the map from rerouted queries to oracle points is a function that is injective and does not change over the run: no chaining value is the end of two known chains, and no query answered with the simulator's own randomness becomes a rerouted query later. The losses below bound the probability that this fails. A query is rerouted only if its counter is the length of its message and its block carries the message's zero padding, so distinct messages give distinct rerouted queries (the counter separates lengths, the final flag separates the last block from the others, and the initial state separates the key lengths).

For the BLAKE2s roles of the key, the known chaining values are fixed before the adversary runs ([F and H](#f-and-h), [the digit hash G](#the-digit-hash-g-rb-b6)), so they are sampled first. For BLAKE2b the simulator follows the chains as the adversary builds them ([BLAKE2b](#blake2b)). The simulator is given the public key, so it knows S, but not K or SK.prf: keyed BLAKE2b is rerouted for every key.

## F and H

F and H start with the seed block $S \,\|\, 0^{44}$, compressed over the initial state with counter 64. Its output, the chaining value $h_S$, is one value per key. The second block is final, with counter 106 (F) or 126 (H). It holds the address and the nodes, padded with zeros, and its first 42 or 62 bytes are the rest of the input, so the input determines the block and the block determines the input.

The simulator samples $h_S$ before the adversary runs. A final compression at $h_S$ with counter 106 or 126 and zero padding is rerouted to the F or H input; nothing else at $h_S$ is. The rerouted queries are fixed from the start and the map is injective, so the simulation is exact: no loss. A chaining value that the adversary reaches from another first block and that equals $h_S$ changes nothing, since the rerouting depends on the chaining value only.

## The digit hash G (RB-B6)

G is the one BLAKE2s-256 call over two blocks whose first block is not the seed block. Its 86-byte input (`Call.point` of `Call.G S A V c`) splits as follows:

| Bytes | Block 1 (counter 64, not final) | Fixed by |
| --- | --- | --- |
| 0–19 | digit label | the specification |
| 20–39 | S | the key |
| 40 | layer | the position |
| 41–48 | tree, big-endian | the position |
| 49 | type 0 | the specification |
| 50–53 | a = leaf | the position |
| 54–61 | b = 0, c = 0 | the specification |
| 62–63 | bytes 0 and 1 of the signed node V | the signer or the forger |

| Bytes | Block 2 (counter 86, final) | Fixed by |
| --- | --- | --- |
| 64–81 | bytes 2 to 19 of V | the signer or the forger |
| 82–85 | the counter c, big-endian | the signer or the forger |
| 86–127 | zero padding | the specification |

Key generation, signing and verification evaluate G only at a position of the hypertree: at layer 0 a tree below $2^{24}$ and a leaf below $2^8$, at layer 1 a tree below $2^{16}$ and a leaf below $2^8$, at layer 2 tree 0 and a leaf below $2^{16}$ (spec section 3, **Position**, with the 32-bit index J). A forger chooses J only among these. So the first block of every G evaluation of the experiment lies in the set

$$B_S = \{\text{digit label} \,\|\, S \,\|\, A \,\|\, v : A \text{ an address of a position}, v \in \{0,1\}^{16}\},$$

which S fixes, of size $N_S = 2^{16} (2^{32} + 2^{24} + 2^{16}) = 2^{48} + 2^{40} + 2^{32} \approx 2^{48.006}$. At a given address an attacker controls 16 bits of the first block.

**The argument.** After S is drawn, the simulator samples the chaining values $h_b$ of all $b \in B_S$ (the compression over the initial state with counter 64) before the adversary runs. A final compression at a chaining value $h_b$ with counter 86 and zero padding is rerouted to the G input $b \,\|\, m$, where $m$ is the first 22 bytes of the block. The rerouted queries are fixed from the start, so no query changes status during the run. The map is a function and injective exactly when $b \mapsto h_b$ is injective on $B_S$. The $h_b$ are $N_S$ independent uniform 256-bit values, so

$$\Pr[\,b \mapsto h_b \text{ is not injective on } B_S\,] \le \binom{N_S}{2} 2^{-256} = \frac{N_S (N_S - 1)}{2^{257}} < 2^{-160.98}.$$

That is the loss of G. It does not grow with the number of queries: the adversary's own first blocks, inside $B_S$ or not, are answered by the same sampled values or by fresh ones, and a chaining value of its own that equals some $h_b$ is rerouted as G at $b$, which is what the composed hash computes. G shares the chaining values of no other role at its counter: F and H finish with counters 106 and 126, so an equality between $h_S$ and some $h_b$ reroutes nothing twice.

**What the argument uses.** Only the ideal-compression model: $N_S + 1$ values of the BLAKE2s compression at fixed inputs are uniform and independent. It needs the single-key experiment (one S, [assumptions](assumptions.md#hypotheses-on-signers-and-game-semantics)); for $u$ keys the term is $\binom{u N_S}{2} 2^{-256}$, about $2^{-161} u^2$. Presampling $N_S$ values costs the simulator no hash queries in the cost model of [goals.md](goals.md). A simulator that samples the $h_b$ lazily instead pays a further $q N_S/2^{256} \le q/2^{207}$ for a chaining value that the adversary queries before its block.

**No specification change.** The argument holds, so neither fallback of RB-B6 is needed. For the record:

- a seed-block layout, $S \,\|\, 0^{44} \,\|\, A \,\|\, V \,\|\, c$ (110 bytes, one final block after the seed block), would remove the loss but changes every digit hash, the digit vectors and the test vectors, and drops the label that separates G from F at the address of chain step 0;
- BLAKE2b-512 over the 86 bytes is one final block over the initial state, also without loss, but it moves the most frequent call of signing, the counter search, to the slower hash.

The present layout costs less than $2^{-160}$ in the lower-order term $\eta$.

## BLAKE2b

T, I, the parameter hash and the keyed derivations span several blocks, and their later blocks hold bytes that a forger chooses: the chain ends and FORS roots of a forged signature, the message. The simulator follows chains: a nonfinal compression at a known chaining value, with the counter of the next block of a message, makes its answer a known chaining value. The simulation fails when a fresh nonfinal answer equals an initial state (three: key lengths 0, 20 and 40), an earlier nonfinal answer, or the chaining value of an earlier query. At the $i$-th compression there are at most $2i + 1$ such values, so for $q_b$ BLAKE2b compressions in the run (adversary, key generation, signing and verification)

$$\Pr[\text{fail}] \le \sum_{i=1}^{q_b} \frac{2i + 1}{2^{512}} = \frac{q_b^2 + 2 q_b}{2^{512}}.$$

D is one block and needs none of this. For $q_b \le 2^{170}$ the term is below $2^{-171}$.

## The transfer

A compression adversary $A$ with the simulator between it and the oracles is a ROM adversary $A'$. Key generation, signing and the final verification of the compression experiment, run through the simulator, are those of the ROM experiment: that is the per-role lemmas. So

$$\mathrm{Adv}^{\text{comp}}(A) \le \mathrm{Adv}^{\text{ROM}}(A') + \frac{N_S (N_S - 1)}{2^{257}} + \frac{q_b^2 + 2 q_b}{2^{512}}.$$

Each compression query of $A$ makes at most one oracle query of $A'$, and verification makes one oracle query per hash where the composed verification makes at least one compression, so $A'$ has cost at most that of $A$, counted in compressions. With the release theorems, the compression experiment has the bounds of the release theorems with the two losses added to $\eta$.

**The signed messages.** $q_b$ counts the BLAKE2b compressions of the signing oracle, and these grow with the length of the signed messages: a signing query hashes its message up to $2^{33}$ times (the randomizer and I for each of up to $2^{32}$ counters). Two long signed messages can reach one chaining value inside the signer's chains with a probability that grows with their length and that $q$ and $q_s$ do not bound. So the cost model of the compression experiment bounds every signed message to fewer than $2^{64}$ bytes. A hash over such a message takes at most $2^{57} + 3$ compressions, and the trees that a signing query and key generation build take far fewer than the bounds used below. The BLAKE2b term is taken at $q_b = q + 2^{96} q_s + 2^{64}$: $2^{96}$ compressions per signing query and $2^{64}$ for key generation. For $q \le 2^{160}$ and $q_s \le 2^{28}$ it is at most $2^{-189}$.

B6-C starts only after the custody and regular theorems are proven against the idealized B6. It adds the compression experiment and the proofs below the ROM line; `Surface/Oracle.lean` and the release theorems stay.

## In Lean

**The model.** `Surface/Compression.lean` (review surface, not yet in `fv/REVIEWED`):

- `Input W`: the input `(h, m, t, f)` of `F`, with `t : Fin (2 ^ (2 * w))`; `compSpec`: one oracle per `Query`, BLAKE2s (`Input UInt32 → Vector UInt32 8`) or BLAKE2b (`Input UInt64 → Vector UInt64 8`); `compressS`, `compressB`: one compression as a query;
- `compressBlocksWith`, `BLAKE2With`, `digest`, `hashWith`: `compressBlocks`, `BLAKE2` and `hash` of `Surface/Blake2.lean` for a compression function in a monad, from `Blake2.initState` and over `Blake2.blocks`;
- `Spec.Hashes.compression`: the four primitives with every compression a query;
- `Compression.experiment`, `Compression.advantage`, `Compression.Adversary.QueryBound`: the experiment of `Surface/Games.lean` with the compression oracles, and its cost in compressions, with signed messages of fewer than $2^{64}$ bytes (`signLength`);
- `Compression.BoundC`, `SecurityLevelC`, `CustodyBoundC`, `RegularBoundC`: the release statements of `Surface/Statements.lean` for the compression experiment, with the lower-order condition `Statements.LowerOrder`.

`Surface/Compression.lean` is in the globs of the library `BonsaiProofs` (`lakefile.toml`), and `Audit.lean` imports the modules that use it (`ROM/B6CBlake2.lean`, `ROM/B6CRoles.lean`, `ROM/B6CSim.lean`, `ROM/B6CFinal.lean`).

**Proven** (axioms `propext`, `Classical.choice`, `Quot.sound`):

- the composition is BLAKE2 (`ROM/B6CBlake2.lean`): `F` reads the counter modulo $2^{2w}$ (`F_counter_mod_s`, `F_counter_mod_b`), `hashWith` with `F` is `Blake2.hash` (`hashWith_F`), and `Hashes.compression` with the oracles answered by `F` is `Hashes.blake2` (`hashes_compression_F`);
- blocks determine the message (`ROM/B6CBlocks.lean`): `LEWord` for both word types, `block_congr`, `getD_of_block_eq`, `block_append_left`, `block_append_right`, and `eq_of_blocks_eq`: two messages of one length with the same unkeyed blocks are equal;
- the roles as compressions (`ROM/B6CRoles.lean`): `hashWith_prefix` (a one-block prefix is one compression over the initial state, then the chain over the rest: the cached seed-block state); `F_compression`, `H_compression` (the seed block of S, `seedQuery`, then one final query with counter 106 or 126); `G_compression` (its first block, `digitQuery`, then one final query with counter 86); `T_compression` (the BLAKE2b seed block, `seedQueryT`, then the chain over the address and nodes); `F_final_inj`, `H_final_inj`, `G_final_inj` (within one key the blocks of the queries determine the call, through ENC2); `digitQuery_mem` (the first block of G at a position of a path is in $B_S$);
- the loss of G (`ROM/B6CDigit.lean`, imported by `Audit.lean`): `digitBlocks S` is $B_S$ as a list, `length_digitBlocks` gives $N_S = 2^{48} + 2^{40} + 2^{32}$, `digitPrefix_mem` the membership at every position of a path, `prEvent_not_nodup_sampleList_le` the birthday bound for independent samples, and `prEvent_digitCollision_le` the bound $\binom{N_S}{2} 2^{-256} \le 2^{-160}$ for the chaining values of the distinct blocks of $B_S$.
- the transfer (`ROM/B6CTransfer.lean`): `Simulation mode loss` says that every compression adversary has an adversary of the idealized model with the same cost and signing queries whose advantage is at most `loss q qs` smaller; `boundC_of_simulation` carries a bound of the idealized model to the compression model with `loss` added to $\eta$ and the same $c$, $c_0$. `lossC` is $\binom{N_S + 1}{2} 2^{-256} + (q_b^2 + 2 q_b)/2^{512}$ with $q_b = q + 2^{96} q_s + 2^{64}$; the first term, about $2^{-160.99}$, is the probability that the $N_S + 1$ presampled values of BLAKE2s (the seed block of S and $B_S$) are not distinct. `custody_eta_lossC_le` and `regular_eta_lossC_le`: the lower-order terms of `custody_release_shared_prf` and `regular_release_shared_prf` plus `lossC` are at most $2^{-160}$ for $q \le 2^{160}$, so the sum satisfies `LowerOrder`;
- the simulator (`ROM/B6CSim.lean`): `stepS` and `stepB` answer one compression as programs over one table of randomness, `tapeSpec`: the hash oracles, the simulator's own answer at each compression query, and one chaining value for each chain of BLAKE2b blocks (`midSpec`, keyed by the key length and the blocks); `simImpl` is the handler of the compression adversary's oracles; `simAdversary A` samples the chaining values of `firstBlocks S` for the seed of its public key and runs `A` against `simImpl`. A final compression at a presampled value, or after a known BLAKE2b chain, is rerouted to the hash oracle at the message it completes (`decodeFinal`, whose candidate is accepted only if its key length, blocks and final counter are those of the query; `#guard` tests read back the inputs of F, H, G, T and keyed BLAKE2b); a nonfinal compression that extends a known BLAKE2b chain reads the chaining value of the longer chain, which becomes a known chain;
- **the cost relation** (`ROM/B6CSim.lean`): `simAdversary_queryBound`: if `A` has cost at most $q$ and at most $q_s$ signing queries, `simAdversary A` makes at most $q$ hash queries, verification included, and at most $q_s$ signing queries. Each step of the simulator makes at most one hash query (`isQueryBoundP_run'_bind`), and verification with the composed primitives is verification against the hash oracles answered by `composeImpl` (`verify_compression_eq`, from the naturality of `verify`), where each hash takes at least one compression whose last answer can be any value (`isQueryBoundP_of_simulateQ`, `hash_bound`, `digest_wordsOf`);
- **the simulation bound** `ROM.B6C.simulates` (`ROM/B6CFinal.lean`): for every compression adversary `A` of cost $q$ whose $q_s$ signing queries are within the budget, `Compression.advantage mode A ≤ Games.advantage mode (simAdversary A) + lossC q qs`, in both key modes;
- the release statements of the compression model, `ROM.B6C.custodyBoundC : CustodyBoundC (17/8 + 2/2^160) 0 (η + lossC)` and `ROM.B6C.regularBoundC` with $c = 45/16 + 2/2^{160}$, where $\eta$ is that of `custody_release_shared_prf` and of `regular_release_shared_prf`. `Audit.lean` registers them as the release theorems `custody_releaseC` and `regular_releaseC`, with the constants written out.

**The proof of the simulation bound.** One experiment, `xExp` (`ROM/B6CGames.lean`), has the hash evaluations of key generation, of the signing oracle and of the final verification as queries to the hash oracles, and the compression queries of the adversary as queries to the compression oracles. Four handlers run it:

- `implR`: every honest hash is composed from compressions, and one lazily sampled compression function answers all compressions. From the table of the presampled first blocks of BLAKE2s, this is the compression experiment (`advantage_eq_implR`, `ROM/B6CEndR.lean`: the presampled values are sampled in advance, which does not change the output distribution);
- `progI`: an honest hash reads the table at its point, and a compression is a step of the simulator. This is the experiment of the simulated adversary (`advantage_eq_progI`, `ROM/B6CEndI.lean`: the hash cache of the idealized experiment and the simulator's table are one lazily sampled table);
- `progL`, the lazy game: `progI`, where an honest hash also lists the table entries that the compression experiment samples during the hash and the simulator does not (`pts`: the chaining values inside a BLAKE2b hash, and the simulator's own answer at the final compression of a BLAKE2s hash after a presampled block);
- `progE`, the eager game: `progL` with these entries sampled at the honest hash.

The steps between them (`ROM/B6CCouple.lean`): `progL` with the list forgotten is `progI` (`run_progL_proj`), and sampling the listed entries (`fill`) after a step of `progL` is sampling them before the step of `progE`, since queries to a lazily sampled table commute (`intertwines_fill`). So an event of the output has one probability in `progE` and in `progI` (`prEvent_progE_eq_progI`).

`viewR` reads the compression function that a table stands for: at BLAKE2s what the simulator answers; at a BLAKE2b compression from the chaining value of a chain of the table, the chaining value of the longer chain or the hash answer at the message it completes; elsewhere the own answer. The **bad event** `Bad S` of a table: two chains with one chaining value; an own answer at a BLAKE2b compression that extends or completes a chain of the table; or a BLAKE2s hash entry that is not a call of F, H or G of the key. **The domination** (`DomE`, VCVio's `QueryImpl.DominatedUntilBad`): from a state of the invariant `InvE` without the bad event, a step of `progE` read through `viewR` and restricted to a good final table puts on every event at most the mass of the step of `implR`. It is proven for each class of queries: uniform sampling and BLAKE2s, exactly (`ROM/B6CDomS.lean`); an honest BLAKE2b hash, by induction along its chain (`ROM/B6CDomH.lean`); and a BLAKE2b compression of the adversary (`ROM/B6CDomB.lean`). The invariant `InvE` (`ROM/B6CInv.lean`) holds at the start for distinct presampled values (`invE_init`), and every step keeps it (`preservesInv_invE`, `ROM/B6CInvE.lean`). So the compression experiment wins at most as often as the eager game wins or ends bad (`prEvent_run_implR_le`, `ROM/B6CMain.lean`).

**The bad event** (`badBound`, `ROM/B6CBad.lean`): for a computation with weighted budget $N$ in BLAKE2b chaining values whose honest BLAKE2s points are calls of F, H or G, the eager game ends bad with probability at most $(N^2 + 2N)/2^{512}$. The eager game is the lazy game followed by the fill. In the lazy game every chain of the table is a known chain of the simulator, so no own answer has the shape of a chain; the table goes bad only when a fresh chaining value, drawn by the simulator or by the fill, hits a forbidden value: a chaining value of the table or the input of an own BLAKE2b answer. At the $k$-th event (a fresh chaining value or a new own BLAKE2b answer) there are at most $k + 2$ forbidden values, and $\sum_{k=1}^{N} (k + 2) \le N^2 + 2N$.

**The two compression counts** (`ROM/B6CCount.lean`): key generation makes at most $3 + 2^{16} \cdot 427$ hash queries, each over at most 1210 bytes, so fewer than $2^{64}$ BLAKE2b chaining values (`keyGen_charge`); a signing query on a message of fewer than $2^{64}$ bytes makes at most $2^{38}$ hash queries, each with fewer than $2^{58}$ chaining values, so at most $2^{96}$ (`sign_charge`); and every BLAKE2s point of key generation, signing and verification is a call of F, H or G whose first block is presampled (`keyGen_good`, `sign_good`, `verify_good`). With the adversary's compressions and the verification of its output, which a composed hash charges one compression per block, the experiment has weighted budget $q_b = q + 2^{96} q_s + 2^{64}$ (`xExp_charge`, `ROM/B6CCharge.lean`).

**The assembly** (`simulates_of`, `ROM/B6CMain.lean`): for distinct presampled values the compression experiment wins at most as often as the simulated adversary plus $(q_b^2 + 2 q_b)/2^{512}$; the presampled values collide with probability at most $\binom{N_S + 1}{2} 2^{-256}$ (`prEvent_firstBlocks_collision_le`).

**VCVio.** The proof uses `QueryImpl.DominatedUntilBad` (domination until a bad event through a map of states), `QueryImpl.Intertwines` (the fill), and the commutation of queries to a lazily sampled table (`randomOracle.evalDist_simulateQ_run_bind_simulateQ_run_swap`). `OracleComp.RandomOracleRouting.evalDist_route_lazy` (`RandomOracle/Routing.lean`) needs finite input types, one answer type and the empty cache, so it does not apply to the hash oracles, whose inputs are byte strings of any length. `RandomOracleRouting.evalDistEq_run_relabel` (`RandomOracle/RoutingRelabel.lean`) has none of these restrictions: an injective map of inputs with bijections of answers, from any cache. It fits a rerouting that is fixed in advance, as that of BLAKE2s once the presampled values are distinct, but a BLAKE2s answer is the 20-byte hash answer and 12 bytes of the simulator, two queries for one. `RandomOracleEncoding` (`RandomOracle/Encoded.lean`) has that shape (a typed answer completed with a private value, `ofSplit`), from the empty cache. The BLAKE2b chains are discovered during the run, and no VCVio piece follows them; `QueryImpl.AgreeUntilBad` and `QueryImpl.IntertwinesOn` with a probabilistic fill of the intermediate chain values, as in `Encoded.lean`, are the generic tools.
