# Bonsai’s ideal compression proof — chaining values, the digit hash, and T10

A companion to [Section 11 of the roadmap](sphincs-roadmap.typ). The starting questions concern BLAKE2. The main proof idea concerns **when an adaptive program decides to make its next query**.

| Question | Short answer |
|---|---|
| T6 → T10 or T9 → T10? | Start at T6’s decomposition of a forgery. T9 and T10 use similar counting arguments on different oracles. |
| Does fixing the IV prevent birthday collisions? | No. The adversary can choose two first blocks starting from the same IV. A second preimage has one side fixed in advance. |
| Does a birthday collision imply a Bonsai forgery? | No. For the digit hash $G$, a useful collision must help reproduce an honest target at the required address. |
| Does the position counter provide domain separation? | Yes, between positions. Two prefixes that reach the same state at the same position remain indistinguishable under a common continuation. |
| Why does T10 pay extra compared with T9? | To share a compression budget, the proof compares counts from different games. It tests each count on a short prefix of the execution. |

The [release theorems](BonsaiProof/Theorems.lean) bound single-key EU-CMA advantage by $ct$ with **zero additive term**. Write $\varepsilon=2^{-160}$ and $t=q\varepsilon$, where $q$ counts the adversary’s compression queries **including verification of its output**.

| Profile | Maximum signing queries | $c$ | $160-\log_2 c$ |
|---|---:|---:|---:|
| Custody | $2^{28}$ | $5/2$ | 158.68 bits |
| Regular | $2^{21}$ | $41/16$ | 158.64 bits |

## 1. Why the proof starts at T6

Sample a complete random table $g$ for the two compression functions. For fixed $g$, BLAKE2 defines a deterministic hash family $H_g$. An adversary $A_g$ can answer the compression queries of $A$ from that table. [Averaging.lean](BonsaiProof/Compression/Averaging.lean) proves the exact identity

$$
\operatorname{Adv}_{\mathrm{ICM}}(A)
=\mathbb E_g\!\left[\operatorname{Adv}_{\mathrm{SM}}(H_g,A_g)\right].
$$

Apply the key changes of T6 for each fixed table and stop at its last game, `game3`. A forgery there implies [at least one of a list of events](BonsaiProof/StandardModel/DigitCollSplit.lean), including a covered digest, a collision with an honest node, a guess of a hidden input, or exhaustion of a counter search. The events can overlap. [EventAssembly.lean](BonsaiProof/Compression/EventAssembly.lean) adds their probability bounds.

Why stop there? If we gave each event the entire budget $q$, the same queries would be counted over and over. Instead, each event proof identifies the **shape of a compression query** that can contribute to it. The shape can depend on the BLAKE2 variant, counter, final flag and address in the block. We can then add the weights of each query before summing over the run.

T9 does something similar for whole hash calls. Transferring T9 through a simulator that reproduces all compression transcripts would also require handling observable collisions of intermediate states. Section 6 shows why the forgery proof can afford to let some of those collisions happen.

## 2. How a query can cost two units

Take a public FORS leaf $y=F(x)$ with secret $x$. A query at $x'$ can help in two ways. It can guess $x$ itself, or a different $x'$ can give the planted target $y$. The proof assigns one unit to each possibility. A unit represents a charge of $\varepsilon$ in the probability bound.

Here are the important cases of [`wEv` and `weightsEv_le`](BonsaiProof/Compression/Release.lean). Each entry is an upper bound on the weight assigned by the proof.

| Final compression | Custody target weight | Regular target weight | Hidden-input weight |
|---|---:|---:|---:|
| $F$ at a WOTS chain address | 1 | 1 | 1 |
| $F$ at a FORS leaf address | 1 | 1 | 1 |
| $D$ for the message digest | 1 | 2 | 0 |
| $H$ at an address used for a derived sibling in regular mode | 1 | 2 | 0 |
| Other $H$ | 1 | 1 | 0 |

For regular keys, the [prepared-randomizer bound](BonsaiProof/Compression/ItsrRegTwin.lean) assigns weight two to a final of $D$. A final of $H$ can count toward both an ordinary tree collision and a [derived-sibling preimage](BonsaiProof/Compression/SibSafe.lean). Neither shape can guess a hidden WOTS or FORS input.

Let $T$ be the expected sum of target weights in `game3`, scaled by $\varepsilon$. Let $a$ be the corresponding scaled count of the two hidden shapes. **Both are measured on the same run.** Every row has total weight at most two, and the two hidden shapes are disjoint. Hence

$$
T+a\le 2t,\qquad a\le t.
$$

The difficulty is that the bound on guessing hidden inputs uses a different quantity, $Y$. It comes from two ideal experiments, one hiding WOTS chain values and one hiding unopened FORS secrets. We need to relate $Y$ to $a$.

### Why a joint game helps custody more than regular

Suppose we could hide both families in one ideal game. Then their two counts together would be at most $q$ on every run. This would give $Y\le t$.

For **custody**, every target weight is at most one. We can add $T\le t$ and $Y\le t$ even though they come from different games. That finishes the main accounting.

For **regular**, consider a simplified record of ten queries, six finals of $D$ and four hidden-shape finals of $F$. The target weight is $6\cdot2+4=16$. The same record has room for four hidden charges, giving twenty in total. A separate bound of ten hidden charges from another game would give $16+10=26$. Those extra six units come from combining incompatible upper bounds. This example illustrates the accounting only.

In symbols, $T\le 2t-a$ and $Y\le t$ give only $T+Y\le 3t-a$. We need to control **how much $Y$ can exceed $a$**. A joint game could simplify that comparison by giving us a single count to transfer. Eliminating the comparison entirely would require another argument, for example a tighter bound on the target weights or a way to count the targets in the same ideal game.

## 3. The prefix argument

### Why counting guesses in the real game fails

Consider a toy experiment with a uniform secret $x$ in a space of size $2^{160}$ and a random function $F$ with the same output size. Publish $y=F(x)$. Try a fixed candidate $x_1$. Try a distinct $x_2$ only if $F(x_1)\ne y$.

The first query can stop the search in two ways. It can guess $x$, or it can hit $y$ by accident. Conditional on $x_1\ne x$, the accidental match has probability $\varepsilon$. Thus, for the real count $R$,

$$
\begin{aligned}
\Pr[R>1] &= (1-\varepsilon)^2,\\
\Pr[\text{query }x] &= \varepsilon+\varepsilon(1-\varepsilon),\\
\Pr[\text{query }x]-\varepsilon\,\mathbb E[R]
&= \varepsilon^2(1-\varepsilon)>0.
\end{aligned}
$$

A successful guess can shorten the run. Multiplying the real expected count by $\varepsilon$ underestimates success even with just two tries.

In the ideal experiment, sample $y$ independently of the table. The second query occurs with probability $1-\varepsilon$. The ideal count $I$ now satisfies $\varepsilon\,\mathbb E[I]=\varepsilon+\varepsilon(1-\varepsilon)$, exactly the real success probability in this example.

**The useful observation is that only the first answer can change whether the second query is asked.** The same observation works at every query number.

### Stop before issuing query $j+1$ of the chosen shape

Pick one hidden family and a threshold $j$. Count the recorded queries of that shape. To test whether the final count exceeds $j$, run the following program under either the real or the ideal handler.

1. Execute the original program, including all its other queries and signing calls.
2. As soon as it requests query $j+1$ of the chosen shape, return true **without sending that query to the handler**.
3. If the program terminates first, return false.

The shape is known from the request. Its answer cannot change whether the request was made. This is a prefix of the adaptive execution, possibly containing many queries of other shapes. There is no fixed schedule and no new limit on the original adversary.

Two facts do different jobs here.

- **Stopping preserves the test.** Under each handler separately, the stopped program returns true with exactly the probability that the full count exceeds $j$. [`prefix_record`](BonsaiProof/Compression/Prefix.lean) proves this and bounds the number of charged queries it executes.
- **The family’s game comparison bounds the difference.** Its existing proof charges at most $\varepsilon$ per eligible query for a hidden guess. Applying that comparison to the stopped program costs at most $j\varepsilon$. This step uses the WOTS or FORS proof. Stopping alone says nothing about how close two arbitrary handlers are.

For the ideal and real counts $I$ and $R$ of this family, we get

$$
\Pr[I>j]\le \Pr[R>j]+j\varepsilon.
$$

At $j=0$, the comparison is free. At $j=1$, it costs at most one guess. With $q=4$, the four comparisons cost at most $0,\varepsilon,2\varepsilon,3\varepsilon$.

### Add the probabilities to recover the count

For any integer $0\le I\le q$, exactly $I$ of the statements $I>0,\ldots,I>q-1$ are true. Taking expectations and summing the comparisons gives

$$
\mathbb E[I]=\sum_{j=0}^{q-1}\Pr[I>j]
\le \mathbb E[R]+\varepsilon\frac{q(q-1)}{2}.
$$

Here is the reusable form of [`count_le_of_prefix`](BonsaiProof/Compression/Prefix.lean). Let $C$ count the same shape in a reference game. Suppose the discrepancy for each test is bounded by a fixed error $\delta$ plus a cost $\lambda$ per earlier query of that shape. For $I\le q$,

$$
\begin{aligned}
&\Pr[I>j]\le \Pr[C>j]+\delta+j\lambda
   \quad\text{for every }0\le j<q\\
&\quad\Longrightarrow\quad
\mathbb E[I]\le \mathbb E[C]+q\delta+\lambda\frac{q(q-1)}{2}.
\end{aligned}
$$

No independence between the tests is needed. In Bonsai the reference game is `game3` and $\lambda=\varepsilon$. For FORS the real count agrees with the reference count, so $\delta=0$. For WOTS the comparison allows the average exhaustion probability $\delta$ per test. The release uses the loose bound $\delta\le 1/8192$.

Each ideal count bounds the number of guesses charged by its hidden-input proof. Multiply by $\varepsilon$ to convert queries to probability and add the two families.

$$
\begin{aligned}
Y &\le a+2\varepsilon^2\frac{q(q-1)}{2}+t\delta\\
  &\le a+t^2+t/8192.
\end{aligned}
$$

The factor two comes from two separate triangular sums. The two factors of $\varepsilon$ have different origins. One bounds the change in a test probability. The other converts an expected query count into a guessing bound.

The earlier comparison charged the entire run whenever the games diverged. This gave $Y\le a+tY+t\delta$ and introduced a factor $1/(1-t)$. Stopping each test at the first point where its outcome is known removes the dependence on $Y$ from the right side.

## 4. From the comparison to T10

Substitute the estimate for $Y$ into $T+Y$. The $a$ that occurs in $T+a\le 2t$ is exactly the quantity we have recovered. This is where the prefix argument also resolves the regular-key example.

The [exact FORS coverage fractions](BonsaiProof/Numerics/ForsCoverage.lean) give rates at most $s\varepsilon$, with $s=3/32$ for custody and $s=5/32$ for regular. The other small terms fit in $t/512$. For positive $q$ in the nontrivial range, the calculation in [Release.lean](BonsaiProof/Compression/Release.lean) gives

$$
\operatorname{Adv}\le (2+s)t+t^2+
\left(\frac{1}{8192}+\frac{1}{512}\right)t.
$$

The quadratic term explains the difference between this calculation and the published linear coefficient. At $q=2^{128}$ it contributes only $2^{-32}t$. The release must also cover much larger budgets.

Both proposed coefficients satisfy $c\ge 5/2$. Whenever $ct\le 1$, we have $t\le 2/5$, so $t^2\le (2/5)t$. The same arithmetic works for both profiles.

$$
\begin{aligned}
2+\frac{3}{32}+\frac{2}{5}+\frac{1}{160}&=\frac{5}{2},\\
2+\frac{5}{32}+\frac{2}{5}+\frac{1}{160}&=\frac{41}{16}.
\end{aligned}
$$

The allowance $1/160$ covers $1/8192+1/512$. For regular keys, [`kN_succ_le_of_le`](BonsaiProof/Compression/ItsrRegSplit.lean) also checks the condition needed for the weight of two on prepared randomizers throughout this range,

$$
q+2^{64}+q_s 2^{96}+1\le 2^{159}
\quad\text{when}\quad 5q\le 2\cdot 2^{160},\quad q_s\le 2^{21}.
$$

For $ct>1$ the probability bound is automatic. At $q=0$, the adversary cannot pay for verification.

## 5. What survives a change to Bonsai?

The transferable part is the test for reaching the next query. Here is how to use it when a hash encoding, signing procedure or hidden family changes.

| Proof obligation | What to check | Lean entry points |
|---|---|---|
| Recognize a charged query | Decide its class before receiving its answer. Show that the recorded count only increases and bounds the charges in the stopped run. | [`HasPrefix` and `prefix_record`](BonsaiProof/Compression/Prefix.lean) |
| Compare handlers locally | Prove the hidden-guess comparison for programs like the stopped test, including any restrictions on honest queries. | [`prefixW` and `prEvent_rcW_tail`](BonsaiProof/Compression/WalkCount.lean), [`prefixO` and `prEvent_rc_tail`](BonsaiProof/Compression/OpenCount.lean) |
| Recover a common count | Relate the real experiment’s record to `game3`. Keep any fixed error explicit. | [`prEvent_rcW_real_le`](BonsaiProof/Compression/WalkCount.lean), [`openCountR_eq`](BonsaiProof/Compression/OpenCount.lean) |
| Recheck the weights | Check which classes can overlap under the new encoding and how much each query can cost. | [`weightsEv_le`](BonsaiProof/Compression/Release.lean) |
| Sum and scale | Apply the tail-sum identity, then check the numeric budget. | [`count_le_of_prefix`](BonsaiProof/Compression/Prefix.lean), [`prefix_pair_le` and `total_le`](BonsaiProof/Numerics/IcmEvents.lean) |

For example, changing an address encoding can affect which queries qualify for each family and whether they overlap. The identity for the expectation stays the same. If the class could only be recognized **after** seeing the answer, the argument for stopping before that answer would need to change.

The experimental joint game on `fv6-icm-joint` at `14fab6c` proves a shared budget for a parameterized setup and signer. Connecting it to Bonsai would require constructing the FORS challenges before the first WOTS pass computes the signed nodes, preserving stored chain answers and FORS opening marks together, and proving that the whole execution agrees with `game3`. The released proof keeps those comparisons separate. Neither T10 theorem depends on the experimental game.

## 6. Chaining values and the digit hash

The word *prefix* has two meanings here. Section 3 stops a **program** after part of its execution. This section concerns a **message** after some of its blocks have been hashed. The extra cost of comparing hidden counts and the cost of colliding chaining values have different origins.

### What fixes the identity of an oracle point?

In the [ROM](BonsaiSpec/Security/Oracle.lean), the variant, key, personalization and complete input identify one oracle point. Distinct encodings of $(S,A,X)$ give independent answers, so it is convenient to think of $F_{S,A}(X)$ as a separate random function for every seed and address.

In the [ICM](BonsaiSpec/Security/Compression.lean), there is one ideal compression function per variant. Its input consists of the chaining value $h$, block $m$, byte count $b$ and final flag $f$. Anyone can query that tuple, including at an $h$ they do not know how to reach. For an actual hash computation,

$$
h_i=C(h_{i-1},m_i,b_i,f_i).
$$

The [eight initial values](BonsaiProof/Compression/Simulator.lean) are two for BLAKE2s and six for BLAKE2b. [Decoder.lean](BonsaiProof/Compression/Decoder.lean) proves distinctness within each variant. They determine how the first compression starts. Later queries retain earlier blocks only through $h$, unless those bytes appear again.

| Variant | Key bytes | Personalization | Uses |
|---|---:|---|---|
| BLAKE2s | 0 | Default | $F,H$ |
| BLAKE2s | 0 | `WOT` | $G$ |
| BLAKE2b | 0 | Default | $T$, parameter hash |
| BLAKE2b | 0 | `MSG` | $I$ |
| BLAKE2b | 0 | `DGS` | $D$ |
| BLAKE2b | 40 | Default | Seed derivation |
| BLAKE2b | 20 | `RND` | Randomizer |
| BLAKE2b | 20 | `PRN` | Derived sibling |

In Figure 7, $k_{\mathrm{bytes}}$ is the key length and $n_{\mathrm{bytes}}$ the configured digest length. Both enter $h_0$ with the personalization. The key itself enters through a padded block. The number of blocks $L$ is reflected in the sequence of byte counts and flags. Bonsai configures a 32-byte BLAKE2s digest and takes its first 20 bytes for a node.

### Does fixing the IV force a second-preimage problem?

Fix $h_0$, the byte count and the flag. The map $m\mapsto C(h_0,m,64,0)$ still has many inputs.

- **Choose both blocks.** With enough distinct valid blocks, a collision of the 256-bit state takes about $2^{128}$ trials. Both prefixes start at the correct $h_0$ and are reachable.
- **Match one specified honest state.** Each fresh trial hits it with probability $2^{-256}$. A list of $N_1$ honest states gives an upper bound of $N_1 2^{-256}$ per trial.

Which argument applies depends on what a forgery needs. For [the encodings of $F$ and $H$](BonsaiSpec/Scheme/Hash.lean), the fixed public seed and padding fill the first block. The address and node or children occur in the final block. At a fixed seed, varying the address or node therefore changes the final compression input directly.

For $G$, write the four-byte counter as two halves $u,v$. Its 66 bytes split as follows.

| First block, 64 bytes | Final block, 2 bytes before padding |
|---|---|
| Seed $S$, address $A$, signed node $V$, high counter bytes $u$ | Low counter bytes $v$ |

Two different first blocks that reach the same state give equal outputs for **every common continuation**. The final byte count and flag agree on both paths. Fix one address, one high counter half and two distinct low halves. For each candidate node $V$, evaluate both suffixes and record the pair of 160-bit outputs. Among $2^{128}$ candidate nodes a 256-bit state collision has probability about $0.39$ and forces an equal pair. For a whole-call random oracle, the probability of any equal pair is at most $\binom{2^{128}}{2}2^{-320}<2^{-65}$.

That explains the obstacle to a general transcript simulator. A simulator preserving all such observations would have to account for a difference already visible around the birthday scale. The calculation leaves open reductions concerned only with successful forgeries.

### What makes a collision useful for $G$?

For address $A$, the honest computation fixes a signed node $V_A$ and, when the search succeeds, a counter $c_A$. The digit-collision event requires

$$
G(S,A,V',c')=G(S,A,V_A,c_A),\qquad V'\ne V_A.
$$

Call the first compression a *link* and the second a *final*. Let $\rho=2^{-256}$, let $N$ bound the number of target digests, and let $K$ bound the number of distinct eligible finals at any one state. [`prEvent_chainWin_le`](BonsaiProof/Compression/ChainHit.lean) handles all three orders of the relevant table entries.

1. **Link before final.** A fresh final normally tests one target, costing $\varepsilon$. If several links end at its state, it can test their targets together. At most $q^2\rho$ redundant links are expected, each usable by at most $K$ finals. The extra charge is $\varepsilon K\rho q^2$.
2. **An honest final already exists.** A new link reaching one of the $N_1$ honest states may inherit the digest. Charge $N_1\rho q$.
3. **An adversarial final comes first.** The adversary can try arbitrary states. At most $N\varepsilon q$ fresh finals are expected to return any target digest. A later link must still reach one of their states. Charge $\rho q(N\varepsilon q)$.

The first case allows birthday collisions and charges what they can accomplish. There is no standalone $\rho q^2$ penalty.

For Bonsai, [`bonsai_qG`](BonsaiProof/Generic/TargetCounts.lean) gives $N=2^{32}+2^{24}+2^{16}$. Only the high counter bytes vary in an honest first block at fixed $S,A,V$. Thus [`hN₁_digFirst`](BonsaiProof/Compression/DigitCollWin.lean) uses $N_1\le N2^{16}$. The final block also has only two variable bytes, though [`length_gFin_le`](BonsaiProof/Compression/GHit.lean) conservatively uses $K=2^{32}$.

Substituting these bounds gives the implemented correction beyond the ordinary final-query charge,

$$
\operatorname{gErr}(q)
=2^{-64}t^2+\frac{N}{2^{80}}t+\frac{N}{2^{96}}t^2.
$$

The largest term for $0<t\le 1$ is **linear in $t$** and comes from reaching an honest state. [`gErr_le_47`](BonsaiProof/Compression/Release.lean) proves that even with the additional key-guess term $t2^{-160}$, the sum is at most $2^{-47}t$ for $q\le 2^{160}$. This is why the chaining-value correction makes so little difference to the release constant.

### What does this imply for the hash rule?

The small set of continuations is important for $G$. For a longer hash with many variable suffix blocks, one merged state could be reused for many more finals. The same estimate with a large $K$ may become useless. This is a limitation of the argument, and the mere existence of a 256-bit intermediate state does not establish a forgery.

For the longer $T$ hashes, Bonsai uses BLAKE2b. [TChain.lean](BonsaiProof/Compression/TChain.lean) can afford to exclude bad chaining-value coincidences at cost $(2N_b^2+N_b)/2^{512}$ for its log bound $N_b$. This keeps the analysis of those chains separate from the reusable count comparison in Section 3.

## 7. Which ROM bounds can survive iteration?

The preceding sections describe the baseline at `3ce1dfa`. This section records the proposed
refinements separately so the original argument remains available for review.

An arbitrary collision of the truncated digest costs roughly $2^{80}$ queries in either model.
The distinguishing test needs the *same pair of prefixes* to agree at two specified suffixes.
At one suffix a random oracle also collides easily. At two suffixes its output pair has 320 bits,
while a collision of the 256-bit states suffices in the ICM.

For a single fixed target there is a useful simpler argument. Suppose the initial table contains
just the honest path, the encoding is injective, the counter separates positions, final and
nonfinal points are disjoint, and verification is charged. Trace a different successful input
backwards. Either a fresh final returned the target, or some fresh nonfinal returned the honest
state at its position. Even if the queries arrived out of order, one such table entry must exist.
Each fresh point has one specified target and costs at most $2^{-n}$ for an $n$-bit digest and
states at least that wide. The bound is $q2^{-n}$ regardless of path length. Matching one
specified 256-bit state costs $2^{-256}$ per try, hence at most $2^{-128}$ over $2^{128}$ tries.

For multiple targets it matters which address a final can serve. The address can be chosen
directly. A merged state behind two addresses with different honest digests lets a **single**
suffix succeed against *either* digest. This is a disjunction even though the distinguishing
test uses a conjunction. A final precomputed at an arbitrary state can also acquire its address
later. Thus the absence of a two-suffix requirement does not prove a general switching theorem.

### A budget for two compressions

Keep the setting of Section 6. Let $L,F$ count fresh adversarial links and finals. Let $D$ count
finals with an earlier adversarial link at their state. Pathwise $D\le F$ and $D\le KL$.
Write $b=Nq\rho$. In units of $\varepsilon$ the three orders cost at most

$$
\mathbb E[D]+Kq\rho\mathbb E[L],\qquad
(N_1\rho/\varepsilon)\mathbb E[L],\qquad b\mathbb E[F].
$$

For the first order each new link merges with probability at most $q\rho$, and can add at
most $K$ trials. For the last order charge each final that returns any target for up to $q$
later opportunities to reach it. These are conditional bounds at fresh samples, so they allow
adaptive decisions. When $b\le1$, $D+bF\le F+bKL$. Thus if

$$
Kq\rho + N_1\rho/\varepsilon + KNq\rho\le1,
$$

the whole event costs at most $\varepsilon\mathbb E[F+L]$. This uses the same rate per
compression as the ROM per whole query. It says nothing about simulating a transcript.
Only the encoding and the numerical inequalities depend on Bonsai. A larger suffix space or
more targets requires a new check. The short suffix of $G$ leaves ample room.

### Hidden guesses and future changes

A single random function already exhibits the stopping bias of Section 3. The number of IVs
does not cause it. T9 counts all hidden guesses in one deferred experiment. T10's separate
ideal runs require a comparison before their counts can share one budget. The aim is to
recover the common budget without building tree dimensions into the probability lemmas.

Changing the tree or FORS dimensions requires new counts and coverage fractions. Flattening
the message hash changes the prepared-randomizer argument. Putting a sibling PRF key into
an $F$ payload would require checking address separation and charging raw guesses of the key
there as well as at keyed BLAKE2b blocks. A key-block-only test would miss those guesses.
None of these proposals changes the scheme considered here.

### What Lean now checks on `fv-icm-clean`

The single-target probability argument uses the existing [fresh-hit principle](BonsaiProof/ROM/Target.lean)
after showing that a winning path contains such a point. For the fixed-seed roles $F,H$,
[Role1](BonsaiProof/Compression/OneFinal.lean) supplies the encoding and trace reasoning.
The arbitrary-length path observation above is an informal argument for the stated setup.

For $G$, [ChainHit.lean](BonsaiProof/Compression/ChainHit.lean) proves the amortized version
without defining $D$ in the log. The forward probability divided by $\varepsilon$ is bounded
both by $\mathbb E[F]+Kq\rho\mathbb E[L]$ and by $K\mathbb E[L]$. Take weights $1-b$ and
$b$ on these bounds. This reserves $b\mathbb E[F]$ for the reverse order. The resulting
coefficient of $\mathbb E[L]$ is at most the one above. The implementation multiplies through
by $\varepsilon$ to avoid division. See `chain_budget` and `prEvent_chainWin_le`.

[DigitCollWin.lean](BonsaiProof/Compression/DigitCollWin.lean) proves both inequalities in
`digit_budget` and applies the result in `avg_digitColl_le`. [Release.lean](BonsaiProof/Compression/Release.lean)
now counts the WOT link at 64 and the final at 66 together. The separate correction in Section 6
is historical. The release constants still include the hidden-count comparison.

### Where the joint proof would depend on the signer

The generic part of `fv6-icm-joint` at `14fab6c` separates the private points of two handlers.
Its `Joint.experiment_le` assumes a setup and signer with zero raw queries at either charged
shape. In [WotsReduction.lean](BonsaiProof/StandardModel/WotsReduction.lean), `peekCells`
computes FORS leaves by calling $F$ during WOTS preparation. In
[OpenSigner.lean](BonsaiProof/Compression/OpenSigner.lean), `cellsOX` instead obtains the leaves
from challenges but computes the chains by calling the ordinary chain function. Neither
satisfies the combined hypothesis as written. A reusable solution would factor both through
one interface for cell reads, with the proof of honest reads shared by the two reductions.
A third implementation of the layer passes and the successful-signature opening rule would
create another place to change when the tree layout or digest changes.

The proposed sibling encoding has an additional consequence. If it keeps a separate
`Call.sibling` constructor, then `Call.sibling prf S A` and `Call.F S A prf` would have the
same point. This contradicts the current all-calls theorem `Encodings.point_injective`.
One option would be to represent siblings as $F$ calls and prove separation on the addresses
actually used. The raw key-guess test would still need to cover the new payload location.

## 8. One experiment for both hidden inputs

The distinction in Figure 8 stays inside the proof for $G$. A fresh final still
needs a target hit. Reusing a cached honest answer can avoid that draw. Both
costs now fit the same class budget. The distinction between planted and hidden
tickets has another origin. Even a one-block ideal hash permits both guessing
$x$ and finding an $x' \\ne x$ with $F(x')=F(x)$.

### What changed

[JointHop.lean](BonsaiProof/Compression/JointHop.lean) proves
`Joint.avg_hidden_le` for either mode. Write $t=q/2^{160}$. The probability
of either hidden event on a non-exhausted path is at most $t$. The bound covers
adaptive switching between the two shapes and includes verification.

1. [HiddenJoint.lean](BonsaiProof/Compression/HiddenJoint.lean) applies the
   two deferred guessing bounds to the same ideal run. The ordinary query
   routing in [JointTable.lean](BonsaiProof/Compression/JointTable.lean) and
   [JointBudget.lean](BonsaiProof/Compression/JointBudget.lean) makes the
   private points disjoint. One raw query consumes at most one unit.
2. Challenge all FORS leaves before preparing WOTS. Feed the challenge
   values into the existing layer passes. [JointCells.lean](BonsaiProof/Compression/JointCells.lean)
   proves agreement on the memo and actual chain cells under a fixed table.
   [JointSigner.lean](BonsaiProof/Compression/JointSigner.lean) uses
   `withFors`, `tailFrom` and `signFrom` from the opening signer. The shared
   `cellTail_eq_of_reads` handles both the dummy-secret test and the actual
   signature. Only successful signatures open leaves.
3. [JointReal.lean](BonsaiProof/Compression/JointReal.lean) preserves one
   lazy table across the phases. [JointLink.lean](BonsaiProof/Compression/JointLink.lean)
   witnesses either event on one adversary run. [JointCost.lean](BonsaiProof/Compression/JointCost.lean)
   proves that setup and signing issue no raw queries of either charged shape.

### Why the improvement is different across modes

In custody, the expected planted charge $P$ is at most $t$. To make this true,
a final of $T$ excludes the two keyed starting states. Every such final follows
at least one compression, so reaching either state adds at most $2N_b/2^{512}$
per $T$ bound. This fits the existing allowance. Adding the joint hidden
bound gives $P+t \\le 2t$, with no comparison of counts. Including coverage
and remainders gives $(2+3/32+1/512)t \\le (17/8)t$.
[Release.lean](BonsaiProof/Compression/Release.lean) proves `custodyBoundJoint`
and recovers the reviewed statement at $5/2$ by weakening.

For regular keys, a prepared randomizer can give a digest query weight two,
and a sibling query can carry two targets. These queries cannot guess either
hidden input. If $a$ is the scaled count of the hidden shapes in the real game,
then $P+a \\le 2t$. Substituting the unconditional hidden bound $t$ for $a$
would lose this saving. The current regular proof therefore keeps its two
comparisons and its $41/16$ constant. This is a limitation of the accounting,
not evidence that an adversary benefits from the small number of initial states.

The proof is longer. The layer traversal and the success and opening rules
remain shared. Changing the hypertree or FORS parameters still affects the
read and address lemmas. A new digest or sibling layout needs another check
of eligible points, including `PublicRoles` and the key-guess test.
