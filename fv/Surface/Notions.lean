import Surface.Spec.Sign
import VCVio.CryptoFoundations.PRF
import VCVio.OracleComp.SimSemantics.Append
import VCVio.OracleComp.Constructions.SampleableType.Basic

/-!
# Notions

Definitions D4 to D14 of the notes as experiments and advantages, and the rows A-… for Bonsai.

Plan: `fv/plans/assumptions.md` (the notions, for Bonsai); `fv/sphincs-roadmap.typ`, sections
"The assumptions, formally" and "Where Bonsai bends the roadmap".

The notions are standard-model notions: the hash is a function, not an oracle, and each
experiment is a `ProbComp`. This file does not import the oracle declaration.

**Role.** These are the security properties of the hash functions in the standard-model proof of
SPHINCS+, as the notes (`fv/sphincs-roadmap.typ`) present it, instantiated for Bonsai.
The standard-model theorem T6-B (`Statements.StandardModel`; `t6b_custody` and `t6b_regular` in
`Audit.lean`) bounds the EU-CMA advantage against a hash family `H` by a sum of advantages
against these notions, each for an explicit adversary built from the forger. The release
theorems do not use this file: they are proven in the random-oracle model, where each of these
properties becomes a bound on an oracle event. Every notion is a definition, an advantage, never
an `axiom`; a statement that uses one says how large it may be.

**Generic part.** A collection (D4) has a public parameter `P`, queries `Q` with a tweak in `T`,
and digests `Y`. A member has its own tweaks `A`, embedded into `T`, and messages `X`. Each
two-stage notion runs a first stage without the public parameter, against a challenge oracle and
the collection oracle, and a second stage with the public parameter and without oracles.

The first stage fixes the targets before the public parameter is known, which models the targets
that a signer fixes before an attacker sees them; the collection oracle models the other hashes of
the scheme that the adversary may see. The second stage has no oracle, since with the public
parameter the hash is a known function. Informally, the adversary wins:

- **SM-TCR** (multi-target target-collision resistance): with a second message that collides with
  one target message under that target's tweak;
- **SM-PRE** (multi-target preimage resistance): with a preimage of one target digest, the digest
  of a hidden uniform message; with uniform targets, of one uniform digest;
- **SM-UD** (multi-target undetectability): by telling digests of hidden uniform messages from
  uniform digests;
- **SM-DSPR** (decisional second-preimage resistance): by deciding whether a target has a second
  preimage better than the trivial guess;
- **T-openPRE**: as SM-PRE, but the second stage may open targets, learning their hidden
  messages, and must invert one it did not open; this is the situation of the FORS secrets, of
  which signatures reveal some;
- **PRF**: by telling a keyed function from a random function;
- **ITSR** (interleaved target subset resilience): with a new randomizer, public key and message
  whose digest is covered by the digests of the signing queries, so that a FORS signature for it
  would reveal no new secret;
- **S-TCR(Prop)**: as SM-TCR for the digit hash, where the challenge oracle picks the counter of
  each target by the signer's search, and the adversary needs another node and counter with the
  same digit hash.

| Notes | Here |
| --- | --- |
| D4, collection, DIST, tweak-disjoint oracles | `Collection`, `Member`, `Valid` |
| D5, SM-TCR | `smTcr`, `tcrAdvantage` |
| D6, SM-PRE | `smPre`, `preAdvantage` |
| D6 with uniform targets (A-PREU-H) | `smPreU`, `preUAdvantage` |
| D7, SM-UD | `smUd`, `udAdvantage` |
| D8, SM-DSPR | `smDspr`, `dsprAdvantage` |
| T-openPRE of [BH19], the notion of L7 | `openPre`, `openPreAdvantage` |
| D9, PRF | VCVio's `PRFScheme.prfAdvantage` |
| D10, ITSR | `itsr`, `itsrAdvantage` |
| D14, S-TCR(Prop) | `sTcr`, `sTcrAdvantage` |

`Valid` is checked at the end of the first stage, on all its queries: the challenge tweaks are
pairwise distinct (DIST), and none of them is the tweak of a collection query. An adversary that
violates it loses. The second stage receives the list of challenge queries in the order they were
made, with the answers where the notion draws them, and names a target by its index in that
list. The games put no cap on the number of targets; how many targets an adversary of T6-B uses
is a theorem about that adversary (the target counts, `Bonsai/T6BCounts.lean`).

**Bonsai.** The collection of Bonsai (`collection`) has the four roles F, G, H and T under one
public seed. Its tweak is the pair of the role and the address (`Tweak`), not the address alone:
the digit hash G and step 0 of chain 0 of F have the same address, and D4 forbids a tweak that is
both a challenge tweak and the tweak of a collection query (roadblock RB-T8). The rows of
`fv/plans/assumptions.md`:

| Row | Notion | Member or scheme |
| --- | --- | --- |
| A-PRF-K | `prfAdvantage` | `prfK` |
| A-PRF-SEED | `prfAdvantage` | `prfSeed` |
| A-PRF-MSG, A-PRF-SIB | `prfAdvantage` | `prfPrf` (one key SK.prf for both labels) |
| A-ITSR | `itsrAdvantage` | the digest D(I(·)) of the specification |
| A-UD-F | `udAdvantage` | `memberF` |
| A-TCR-F | `tcrAdvantage` | `memberF` |
| A-PRE-F | `preAdvantage` | `memberF` |
| A-TCR-H | `tcrAdvantage` | `memberH` |
| A-TCR-T18 | `tcrAdvantage` | `memberT 18` |
| A-TCR-T53 | `tcrAdvantage` | `memberT 53` |
| A-FORS-SK | `openPreAdvantage`; by L7, `3 · tcrAdvantage + dsprAdvantage` | `memberF` |
| A-STCR-G | `sTcrAdvantage` | `memberG`, `qualifies`, `smallest` |
| A-PREU-H | `preUAdvantage` | `memberH` |

What each row protects in the scheme:

- A-PRF-K: SK.seed and SK.prf, derived from K. A-PRF-SEED: the one-time and FORS secrets, F of
  SK.seed. A-PRF-MSG and A-PRF-SIB: the randomizer candidates and the derived siblings, both
  BLAKE2b keyed by SK.prf, so one PRF term covers both.
- A-ITSR: FORS coverage, for the digest D(I(·)). `itsrOracle` draws uniform randomizers, at most
  2^32, until the key mode accepts the position, as a regular signer grinds its randomizer; for a
  custody key it answers with the first.
- A-UD-F, A-TCR-F, A-PRE-F: the chains (unrevealed chain values, chain-step collisions, chain
  values at signature positions) and, for A-TCR-F, the FORS leaves. A-TCR-H: Merkle collisions in
  FORS and XMSS trees. A-TCR-T18 and A-TCR-T53: the FORS public keys and the one-time public keys.
- A-FORS-SK: the unopened FORS secrets.
- A-STCR-G: a second node and counter with the digit set of a one-time key; the counter of each
  target is the signer's smallest qualifying counter (`smallest` with `qualifies`).
- A-PREU-H: paths through the pruned subtrees of a regular key. After the PRF hop a derived
  sibling is a uniform value, and a forged path that computes it from children below gives a
  preimage of a uniform target under H.

A-PRF-K, A-PRF-SIB and A-PREU-H have no counterpart in SPHINCS+ or SPHINCS+C.
-/

open OracleSpec OracleComp ENNReal

namespace Surface.Notions

/-! ## Collections (D4) -/

/-- **D4.** A collection of tweakable hash functions with public parameter `P`: a query `q : Q`
names a member, a tweak and a message; `tweak q` is its tweak and `eval p q` its digest. -/
structure Collection (P T Q Y : Type) where
  tweak : Q → T
  eval : P → Q → Y

/-- **D4.** A member of a collection: a tweakable hash function with tweaks `A`, messages `X` and
digests `Y`. `tweak a` is the tweak of `a` in the tweak space `T` of the collection. -/
structure Member (P T A X Y : Type) where
  tweak : A → T
  eval : P → A → X → Y

variable {P T Q A X Y R : Type}

/-- **D4.** The condition on a first stage: the challenge tweaks are pairwise distinct (DIST), and
no challenge tweak is the tweak of a collection query. -/
def Valid [DecidableEq T] (challenge collection : List T) : Bool :=
  decide (challenge.Nodup ∧ ∀ t ∈ challenge, t ∉ collection)

/-- The collection oracle at the public parameter `p`. It records the tweak of each query in the
second component of the state; the first component is the record of the challenge oracle. -/
def collectionOracle {L : Type} (C : Collection P T Q Y) (p : P) :
    QueryImpl (Q →ₒ Y) (StateT (List L × List T) ProbComp) where
  toFun q := do
    modify fun s => (s.1, s.2 ++ [C.tweak q])
    return C.eval p q

/-- The oracles of a first stage: uniform sampling, a challenge oracle and the collection oracle,
over the record of both. -/
def stageOracles {ι : Type} {chal : OracleSpec ι} {L : Type}
    (challenge : QueryImpl chal (StateT (List L × List T) ProbComp)) (C : Collection P T Q Y)
    (p : P) : QueryImpl (unifSpec + (chal + (Q →ₒ Y))) (StateT (List L × List T) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (List L × List T) ProbComp) +
    (challenge + collectionOracle (L := L) C p)

/-- Appends an entry to the record of the challenge oracle. -/
def record {L : Type} (entry : L) : StateT (List L × List T) ProbComp Unit :=
  modify fun s => (s.1 ++ [entry], s.2)

/-! ## SM-TCR (D5) -/

/-- An SM-TCR adversary. `choose` has no public parameter; it queries the challenge oracle on
pairs of a tweak and a message, and the collection oracle. `forge` receives the public parameter
and the targets, and names a target by its index and a message. -/
structure TcrAdversary (P Q A X Y : Type) where
  State : Type
  choose : OracleComp (unifSpec + ((A × X →ₒ Y) + (Q →ₒ Y))) State
  forge : List (A × X) → State → P → ProbComp (ℕ × X)

/-- The challenge oracle of SM-TCR: the digest of the queried tweak and message, which become a
target. -/
def tcrChallenge (m : Member P T A X Y) (p : P) :
    QueryImpl (A × X →ₒ Y) (StateT (List (A × X) × List T) ProbComp) where
  toFun q := do
    record q
    return m.eval p q.1 q.2

/-- **D5, SM-TCR.** The adversary wins if it names a target `(a, x)` and a message `x' ≠ x` with
the same digest under the tweak `a`, and its first stage is valid. -/
def smTcr [SampleableType P] [DecidableEq T] [DecidableEq X] [DecidableEq Y]
    (C : Collection P T Q Y) (m : Member P T A X Y) (adv : TcrAdversary P Q A X Y) :
    ProbComp Bool := do
  let p ← $ᵗ P
  let (state, targets, coll) ← (simulateQ (stageOracles (tcrChallenge m p) C p) adv.choose).run
    ([], [])
  let (j, x') ← adv.forge targets state p
  return match targets[j]? with
    | none => false
    | some (a, x) => decide (x' ≠ x ∧ m.eval p a x' = m.eval p a x) &&
        Valid (targets.map fun t => m.tweak t.1) coll

/-- The SM-TCR advantage. -/
noncomputable def tcrAdvantage [SampleableType P] [DecidableEq T] [DecidableEq X] [DecidableEq Y]
    (C : Collection P T Q Y) (m : Member P T A X Y) (adv : TcrAdversary P Q A X Y) : ℝ≥0∞ :=
  Pr{let win ← smTcr C m adv}[win = true]

/-! ## SM-PRE (D6) -/

/-- An adversary of SM-PRE, SM-PRE with uniform targets and T-openPRE's first stage. `choose` has
no public parameter; it queries the challenge oracle on tweaks, and the collection oracle. `forge`
receives the public parameter and the targets, each a tweak and a digest, and names a target by
its index and a message. -/
structure PreAdversary (P Q A X Y : Type) where
  State : Type
  choose : OracleComp (unifSpec + ((A →ₒ Y) + (Q →ₒ Y))) State
  forge : List (A × Y) → State → P → ProbComp (ℕ × X)

/-- The challenge oracle of SM-PRE: the digest of a hidden uniform message under the queried
tweak. The record keeps the tweak, the hidden message and the digest. -/
def preChallenge [SampleableType X] (m : Member P T A X Y) (p : P) :
    QueryImpl (A →ₒ Y) (StateT (List (A × X × Y) × List T) ProbComp) where
  toFun a := do
    let x ← (($ᵗ X : ProbComp X) : StateT _ ProbComp X)
    record (a, x, m.eval p a x)
    return m.eval p a x

/-- **D6, SM-PRE.** The adversary wins if it names a target `(a, y)` and a message whose digest
under the tweak `a` is `y`, and its first stage is valid. -/
def smPre [SampleableType P] [SampleableType X] [DecidableEq T] [DecidableEq Y]
    (C : Collection P T Q Y) (m : Member P T A X Y) (adv : PreAdversary P Q A X Y) :
    ProbComp Bool := do
  let p ← $ᵗ P
  let (state, targets, coll) ← (simulateQ (stageOracles (preChallenge m p) C p) adv.choose).run
    ([], [])
  let (j, x') ← adv.forge (targets.map fun t => (t.1, t.2.2)) state p
  return match targets[j]? with
    | none => false
    | some (a, _, y) => decide (m.eval p a x' = y) && Valid (targets.map fun t => m.tweak t.1) coll

/-- The SM-PRE advantage. -/
noncomputable def preAdvantage [SampleableType P] [SampleableType X] [DecidableEq T]
    [DecidableEq Y] (C : Collection P T Q Y) (m : Member P T A X Y)
    (adv : PreAdversary P Q A X Y) : ℝ≥0∞ :=
  Pr{let win ← smPre C m adv}[win = true]

/-- The challenge oracle of SM-PRE with uniform targets: a uniform digest. -/
def preUChallenge [SampleableType Y] (_m : Member P T A X Y) :
    QueryImpl (A →ₒ Y) (StateT (List (A × Y) × List T) ProbComp) where
  toFun a := do
    let y ← (($ᵗ Y : ProbComp Y) : StateT _ ProbComp Y)
    record (a, y)
    return y

/-- **SM-PRE with uniform targets** (A-PREU-H). As SM-PRE, with each target a uniform digest
instead of the digest of a uniform message. -/
def smPreU [SampleableType P] [SampleableType Y] [DecidableEq T] [DecidableEq Y]
    (C : Collection P T Q Y) (m : Member P T A X Y) (adv : PreAdversary P Q A X Y) :
    ProbComp Bool := do
  let p ← $ᵗ P
  let (state, targets, coll) ← (simulateQ (stageOracles (preUChallenge m) C p) adv.choose).run
    ([], [])
  let (j, x') ← adv.forge targets state p
  return match targets[j]? with
    | none => false
    | some (a, y) => decide (m.eval p a x' = y) && Valid (targets.map fun t => m.tweak t.1) coll

/-- The advantage of SM-PRE with uniform targets. -/
noncomputable def preUAdvantage [SampleableType P] [SampleableType Y] [DecidableEq T]
    [DecidableEq Y] (C : Collection P T Q Y) (m : Member P T A X Y)
    (adv : PreAdversary P Q A X Y) : ℝ≥0∞ :=
  Pr{let win ← smPreU C m adv}[win = true]

/-! ## SM-UD (D7) -/

/-- An SM-UD adversary. `pick` has no public parameter; it queries the challenge oracle on
tweaks, and the collection oracle. `distinguish` receives the public parameter and the targets,
each a tweak and the answer to it, and outputs a bit. -/
structure UdAdversary (P Q A Y : Type) where
  State : Type
  pick : OracleComp (unifSpec + ((A →ₒ Y) + (Q →ₒ Y))) State
  distinguish : List (A × Y) → State → P → ProbComp Bool

/-- The challenge oracle of SM-UD. In the real world (`real = true`) it answers with the digest
of a hidden uniform message under the queried tweak, and in the ideal world with a uniform
digest. -/
def udChallenge [SampleableType X] [SampleableType Y] (m : Member P T A X Y) (p : P)
    (real : Bool) : QueryImpl (A →ₒ Y) (StateT (List (A × Y) × List T) ProbComp) where
  toFun a := do
    let y ← ((if real then (fun x => m.eval p a x) <$> ($ᵗ X) else ($ᵗ Y) : ProbComp Y) :
      StateT _ ProbComp Y)
    record (a, y)
    return y

/-- **D7, SM-UD**, one world: the bit of the adversary, and its first stage is valid. -/
def smUd [SampleableType P] [SampleableType X] [SampleableType Y] [DecidableEq T]
    (C : Collection P T Q Y) (m : Member P T A X Y) (real : Bool) (adv : UdAdversary P Q A Y) :
    ProbComp Bool := do
  let p ← $ᵗ P
  let (state, targets, coll) ← (simulateQ (stageOracles (udChallenge m p real) C p) adv.pick).run
    ([], [])
  let bit ← adv.distinguish targets state p
  return bit && Valid (targets.map fun t => m.tweak t.1) coll

/-- The SM-UD advantage: the distance between the probabilities of output 1 in the two
worlds. -/
noncomputable def udAdvantage [SampleableType P] [SampleableType X] [SampleableType Y]
    [DecidableEq T] (C : Collection P T Q Y) (m : Member P T A X Y) (adv : UdAdversary P Q A Y) :
    ℝ≥0∞ :=
  𝒟[smUd C m true adv].boolDist 𝒟[smUd C m false adv]

/-! ## SM-DSPR (D8) -/

/-- An SM-DSPR adversary. `choose` is the first stage of SM-TCR. `decide` receives the public
parameter and the targets, and names a target by its index and a bit: whether the target has a
second preimage. -/
structure DsprAdversary (P Q A X Y : Type) where
  State : Type
  choose : OracleComp (unifSpec + ((A × X →ₒ Y) + (Q →ₒ Y))) State
  decide : List (A × X) → State → P → ProbComp (ℕ × Bool)

/-- **D8.** The predicate SP: the message `x` has a second preimage under the tweak `a`. -/
def SecondPreimage (m : Member P T A X Y) (p : P) (a : A) (x : X) : Prop :=
  ∃ x', x' ≠ x ∧ m.eval p a x' = m.eval p a x

open scoped Classical in
/-- **D8, SM-DSPR**, one experiment. With `trivial = false` it returns whether the bit of the
adversary is SP of the target it names (succ). With `trivial = true` it returns SP of that target
(triv). Both require a valid first stage. -/
noncomputable def smDspr [SampleableType P] [DecidableEq T] (C : Collection P T Q Y)
    (m : Member P T A X Y) (trivial : Bool) (adv : DsprAdversary P Q A X Y) : ProbComp Bool := do
  let p ← $ᵗ P
  let (state, targets, coll) ← (simulateQ (stageOracles (tcrChallenge m p) C p) adv.choose).run
    ([], [])
  let (j, b) ← adv.decide targets state p
  return match targets[j]? with
    | none => false
    | some (a, x) => (decide (SecondPreimage m p a x) == (trivial || b)) &&
        Valid (targets.map fun t => m.tweak t.1) coll

/-- The SM-DSPR advantage: `max 0 (succ − triv)`. -/
noncomputable def dsprAdvantage [SampleableType P] [DecidableEq T] (C : Collection P T Q Y)
    (m : Member P T A X Y) (adv : DsprAdversary P Q A X Y) : ℝ≥0∞ :=
  Pr{let win ← smDspr C m false adv}[win = true] - Pr{let win ← smDspr C m true adv}[win = true]

/-! ## T-openPRE (the notion of L7) -/

/-- A T-openPRE adversary. `choose` is the first stage of SM-PRE. `forge` receives the public
parameter and the targets, and may open targets: a query `i` is answered with the hidden message of target `i`.
It names a target by its index and a message. -/
structure OpenPreAdversary (P Q A X Y : Type) where
  State : Type
  choose : OracleComp (unifSpec + ((A →ₒ Y) + (Q →ₒ Y))) State
  forge : List (A × Y) → State → P → OracleComp (unifSpec + (ℕ →ₒ Option X)) (ℕ × X)

/-- The opening oracle: the hidden message of target `i`. It records the opened indices. -/
def openOracle (targets : List (A × X × Y)) :
    QueryImpl (ℕ →ₒ Option X) (StateT (List ℕ) ProbComp) where
  toFun i := do
    modify fun opened => opened ++ [i]
    return targets[i]?.map fun t => t.2.1

/-- **T-openPRE** ([BH19]; L7). As SM-PRE, except that the second stage may open targets. The
adversary wins if it names a target that it did not open and a message with the digest of that
target, and its first stage is valid. -/
def openPre [SampleableType P] [SampleableType X] [DecidableEq T] [DecidableEq Y]
    (C : Collection P T Q Y) (m : Member P T A X Y) (adv : OpenPreAdversary P Q A X Y) :
    ProbComp Bool := do
  let p ← $ᵗ P
  let (state, targets, coll) ← (simulateQ (stageOracles (preChallenge m p) C p) adv.choose).run
    ([], [])
  let ((j, x'), opened) ← (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (List ℕ) ProbComp) + openOracle targets)
    (adv.forge (targets.map fun t => (t.1, t.2.2)) state p)).run []
  return match targets[j]? with
    | none => false
    | some (a, _, y) => decide (j ∉ opened ∧ m.eval p a x' = y) &&
        Valid (targets.map fun t => m.tweak t.1) coll

/-- The T-openPRE advantage. -/
noncomputable def openPreAdvantage [SampleableType P] [SampleableType X] [DecidableEq T]
    [DecidableEq Y] (C : Collection P T Q Y) (m : Member P T A X Y)
    (adv : OpenPreAdversary P Q A X Y) : ℝ≥0∞ :=
  Pr{let win ← openPre C m adv}[win = true]

/-! ## S-TCR(Prop) (D14) -/

/-- An S-TCR(Prop) adversary, for a member whose messages are pairs of a message `X` and a
counter `R`. The challenge oracle answers a tweak and a message with a digest and a counter, or
with `none`. `forge` receives the public parameter and the targets, each with the counter of its
answer, and names a target by its index, a message and a counter. -/
structure STcrAdversary (P Q A X R Y : Type) where
  State : Type
  choose : OracleComp (unifSpec + ((A × X →ₒ Option (Y × R)) + (Q →ₒ Y))) State
  forge : List (A × X × Option R) → State → P → ProbComp (ℕ × X × R)

/-- The challenge oracle of S-TCR(Prop). `search` selects a counter from the set of counters
whose digest satisfies `prop`, or none; the oracle answers with that counter and its digest. The
record keeps the tweak, the message and the selected counter. -/
def sTcrChallenge (m : Member P T A (X × R) Y) (prop : Y → Bool)
    (search : (R → Bool) → Option R) (p : P) :
    QueryImpl (A × X →ₒ Option (Y × R)) (StateT (List (A × X × Option R) × List T) ProbComp) where
  toFun q := do
    let c := search fun c => prop (m.eval p q.1 (q.2, c))
    record (q.1, q.2, c)
    return c.map fun c => (m.eval p q.1 (q.2, c), c)

/-- **D14, S-TCR(Prop).** The adversary wins if it names a target `(a, x)` with counter `c`, a
message `x' ≠ x` and a counter `c'` such that `(x', c')` and `(x, c)` have the same digest under
the tweak `a`, and its first stage is valid. -/
def sTcr [SampleableType P] [DecidableEq T] [DecidableEq X] [DecidableEq Y]
    (C : Collection P T Q Y) (m : Member P T A (X × R) Y) (prop : Y → Bool)
    (search : (R → Bool) → Option R) (adv : STcrAdversary P Q A X R Y) : ProbComp Bool := do
  let p ← $ᵗ P
  let (state, targets, coll) ←
    (simulateQ (stageOracles (sTcrChallenge m prop search p) C p) adv.choose).run ([], [])
  let (j, x', c') ← adv.forge targets state p
  return match targets[j]? with
    | some (a, x, some c) => decide (x' ≠ x ∧ m.eval p a (x', c') = m.eval p a (x, c)) &&
        Valid (targets.map fun t => m.tweak t.1) coll
    | _ => false

/-- The S-TCR(Prop) advantage. -/
noncomputable def sTcrAdvantage [SampleableType P] [DecidableEq T] [DecidableEq X] [DecidableEq Y]
    (C : Collection P T Q Y) (m : Member P T A (X × R) Y) (prop : Y → Bool)
    (search : (R → Bool) → Option R) (adv : STcrAdversary P Q A X R Y) : ℝ≥0∞ :=
  Pr{let win ← sTcr C m prop search adv}[win = true]

/-! ## Bonsai: the collection -/

open Spec

/-- The four roles of the collection. -/
inductive Role where
  | F
  | G
  | H
  | T
  deriving DecidableEq, Repr

/-- The tweak of Bonsai's collection: the role and the address (RB-T8). -/
abbrev Tweak := Role × Address

/-- A query to the collection: a role, an address and the payload of that role. -/
inductive Query where
  | F (A : Address) (X : Node)
  | G (A : Address) (V : Node) (c : UInt32)
  | H (A : Address) (L R : Node)
  | T (A : Address) (X : Array Node)

/-- The tweak of a query. -/
def Query.tweak : Query → Tweak
  | .F A _ => (.F, A)
  | .G A _ _ => (.G, A)
  | .H A _ _ => (.H, A)
  | .T A _ => (.T, A)

/-- The call of the specification that a query is, under the public seed `S`. -/
def Query.call (S : Node) : Query → Call
  | .F A X => .F S A X
  | .G A V c => .G S A V c
  | .H A L R => .H S A L R
  | .T A X => .T S A X

/-- The digest of a query under the public seed `S`: the 20-byte result of its call. -/
def Query.eval (H : Hashes Id) (S : Node) : Query → Node
  | .F A X => (H.F S A X).run
  | .G A V c => (H.G S A V c).run
  | .H A L R => (H.H S A L R).run
  | .T A X => (H.T S A X).run

/-- **D4 for Bonsai.** The collection of F, G, H and T under the public seed, for the hash
family `H`. -/
def collection (H : Hashes Id) : Collection Node Tweak Query Node where
  tweak := Query.tweak
  eval S q := q.eval H S

/-- The member F: tweaks are addresses, messages are nodes. -/
def memberF (H : Hashes Id) : Member Node Tweak Address Node Node where
  tweak A := (.F, A)
  eval S A X := (H.F S A X).run

/-- The member H: messages are pairs of nodes. -/
def memberH (H : Hashes Id) : Member Node Tweak Address (Node × Node) Node where
  tweak A := (.H, A)
  eval S A X := (H.H S A X.1 X.2).run

/-- The member T over `n` nodes: `memberT H 18` is T over the FORS roots and `memberT H 53` is T
over the chain ends. -/
def memberT (H : Hashes Id) (n : ℕ) : Member Node Tweak Address (Vector Node n) Node where
  tweak A := (.T, A)
  eval S A X := (H.T S A X.toArray).run

/-- The member G, the digit hash: its tweaks are the one-time keys, by the address of the digit
hash of the key at a position, and its messages are pairs of a node and a counter. -/
def memberG (H : Hashes Id) : Member Node Tweak Position (Node × UInt32) Node where
  tweak p := (.G, p.digitHash)
  eval S p X := (digitHash H S p X.1 X.2).run

/-- The counter search of the specification on a set of counters: the smallest counter of the
set, from 0 to 2^32 − 1. -/
def smallest (accept : UInt32 → Bool) : Option UInt32 :=
  ((smallestCounter (m := Id) fun c => pure (if accept c then some () else none)).run).map (·.1)

/-! ## Bonsai: the keyed functions (D9) -/

/-- **A-PRF-K.** BLAKE2b-512 keyed by the 40-byte secret K. -/
def prfK (H : Hashes Id) : PRFScheme (Vector UInt8 40) Bytes (Vector UInt8 64) where
  keygen := $ᵗ Vector UInt8 40
  eval K input := (H.query (.blake2bKey40 K input)).run

/-- **A-PRF-SEED.** F with the key SK.seed in the message position; the input is the public seed
and the address. -/
def prfSeed (H : Hashes Id) : PRFScheme Node (Node × Address) Node where
  keygen := $ᵗ Node
  eval skSeed input := (H.F input.1 input.2 skSeed).run

/-- **A-PRF-MSG and A-PRF-SIB.** BLAKE2b-512 keyed by the 20-byte secret SK.prf, for the
randomizer candidates and for the derived siblings. -/
def prfPrf (H : Hashes Id) : PRFScheme Node Bytes (Vector UInt8 64) where
  keygen := $ᵗ Node
  eval skPrf input := (H.query (.blake2bKey20 skPrf input)).run

/-! ## Bonsai: ITSR (D10) -/

/-- The digest D(I(·)) of a randomizer, a public key and a message. -/
def digest (H : Hashes Id) (R : Node) (pk : PublicKey) (M : Bytes) : Vector UInt8 64 :=
  (messageDigest H R pk M).run

/-- `Covered D Ds`: the position of the digest `D` and, in each of the eighteen FORS trees, its
index are those of some digest of `Ds` with the same position. -/
def Covered (D : Vector UInt8 64) (Ds : List (Vector UInt8 64)) : Prop :=
  ∀ t : Fin 18, ∃ D' ∈ Ds, positionJ D' = positionJ D ∧ (forsIndices D')[t] = (forsIndices D)[t]

instance (D : Vector UInt8 64) (Ds : List (Vector UInt8 64)) : Decidable (Covered D Ds) := by
  unfold Covered
  infer_instance

/-- The oracle of ITSR for a key of mode `mode`. On a public key and a message it draws uniform
randomizers, at most 2^32, until the key mode accepts the position of the digest (every position
for a custody key, a live position for a regular key), and answers with the accepted randomizer,
or with `none`. It records the query with the accepted randomizer. -/
def itsrOracle (H : Hashes Id) (mode : Mode) :
    QueryImpl (PublicKey × Bytes →ₒ Option Node)
      (StateT (List (Node × PublicKey × Bytes)) ProbComp) where
  toFun q := do
    let found ← ((smallestCounter fun _ => do
      let R ← $ᵗ Node
      return if acceptsPosition mode (positionJ (digest H R q.1 q.2)) then some R else none :
        ProbComp (Option (UInt32 × Node))) : StateT _ ProbComp _)
    match found with
    | none => return none
    | some (_, R) =>
      modify fun log => log ++ [(R, q.1, q.2)]
      return some R

/-- **D10, ITSR**, for the digest of Bonsai and a key of mode `mode`. The adversary outputs a
randomizer, a public key and a message. It wins if they are not an answered query with its
randomizer, and the digests of the answered queries cover their digest. -/
def itsr (H : Hashes Id) (mode : Mode)
    (adv : OracleComp (unifSpec + (PublicKey × Bytes →ₒ Option Node)) (Node × PublicKey × Bytes)) :
    ProbComp Bool := do
  let (out, log) ← (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (List (Node × PublicKey × Bytes)) ProbComp) + itsrOracle H mode) adv).run []
  return decide (out ∉ log ∧
    Covered (digest H out.1 out.2.1 out.2.2) (log.map fun (e : Node × PublicKey × Bytes) => digest H e.1 e.2.1 e.2.2))

/-- The ITSR advantage. -/
noncomputable def itsrAdvantage (H : Hashes Id) (mode : Mode)
    (adv : OracleComp (unifSpec + (PublicKey × Bytes →ₒ Option Node)) (Node × PublicKey × Bytes)) :
    ℝ≥0∞ :=
  Pr{let win ← itsr H mode adv}[win = true]

end Surface.Notions
