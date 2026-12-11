import Surface.Spec.Hash
import VCVio.OracleComp.Constructions.SampleableType.Basic

/-!
# Random-oracle declaration

The four BLAKE2 oracles (idealized B6). This is the only file that introduces oracles.

Plan: `fv/plans/assumptions.md` (random-oracle declaration).

The release theorems on security are proven in the classical random-oracle model (ROM). This
file states what that model is for Bonsai: which functions become random oracles, and how the
specification is run against them. It is the modelling assumption of those theorems, and a
reviewer must agree with it for their bounds to say anything about BLAKE2.

**Modelling assumption A-ROM.** The four hash primitives of the specification behave as four
independent random functions on their exact input bytes:

- BLAKE2s-256 truncated to its first 20 bytes;
- unkeyed BLAKE2b-512;
- BLAKE2b-512 with a 40-byte key;
- BLAKE2b-512 with a 20-byte key.

For the keyed primitives the key is part of the input, so one primitive under two keys is two
independent random functions. The assumption hides the block structure of BLAKE2: it is B6 in
idealized form, and the step from the iterated hash to these oracles is not proven here
(`fv/plans/stretch-b6.md`).

**What the declaration covers.** Every hash of the scheme, the ten calls of spec section 3
(`Call` in `Surface/Spec/Hash.lean`), is one evaluation of one of the four primitives, so every
hash of key generation, signing and verification is one oracle query. The roles F, H, G and T
share the BLAKE2s oracle or the unkeyed BLAKE2b oracle, but within one key distinct calls have
distinct inputs (ENC2, `Bonsai/Enc.lean`), so the roles behave as separate random functions. The
oracle answers 20 bytes for BLAKE2s and 64 bytes for BLAKE2b, and the specification truncates the
BLAKE2b answers where spec section 3 does. The adversary queries the same four oracles.

**What it does not cover.** The compression function and the block structure of BLAKE2. An
iterated hash with a 256-bit chaining value behaves like a random function only up to about
2^128 queries, below the 160-bit target, and the hash rule of spec section 3 (BLAKE2s only where
a call is one compression after the seed block) is the design's answer. The model that keeps the
block structure, with two ideal compression functions, is `Surface/Compression.lean`; its release
statements hold at the constants of the shared-budget release theorems with a loss added
(`custody_releaseC`, `regular_releaseC` in `Audit.lean`).

The assumption is a modelling choice, expressed by definitions. Nothing is postulated in Lean:

- `Oracle.hashSpec` is the oracle interface. A query is a `Point`, that is, a primitive, its key
  where it has one, and the input bytes. The answer at `p` has type `p.Out`: 20 or 64 bytes.
- `Hashes.oracle` is the instance of `Hashes` in which every primitive is one query to
  `Oracle.hashSpec`, in any monad that can make such queries. With it, `keyGen Hashes.oracle`,
  `sign Hashes.oracle` and `verify Hashes.oracle` are the specification run against the oracles.
  They make no random choice of their own.

`Surface/Games.lean` answers the queries with a lazily sampled random oracle: each point gets a
uniform answer, independent of all other points, the first time it is queried, and the same answer
afterwards. The instances below are what this needs: equality of points is decidable (derived in
`Surface/Spec/Hash.lean`), and each answer type has a uniform sampler.

**The ROM line.** The standard-model modules (`Roadmap/`, `Bonsai/`) must not import this file
or `ROM/`, which CI checks (`fv/scripts/ci_checks.py`). The notions of `Surface/Notions.lean`
treat the hash as a function, and the statement `StandardModel` of `Surface/Statements.lean`
answers the queries of this interface with a fixed hash family, so no random oracle appears in
either.
-/

open OracleSpec OracleComp

namespace Surface

open Spec

namespace Oracle

/-- The hash oracles: one oracle with a query for each `Point`, answering in `Point.Out`. Points of
different primitives, with different keys, or with different input bytes are different queries. -/
abbrev hashSpec : OracleSpec Point := Point.Out

/-- Uniform sampling of the answer at a point: 20 uniform bytes for BLAKE2s, 64 for BLAKE2b. -/
instance : (point : Point) → SampleableType point.Out
  | .blake2s _ => inferInstanceAs (SampleableType (Vector UInt8 20))
  | .blake2b _ => inferInstanceAs (SampleableType (Vector UInt8 64))
  | .blake2bKey40 _ _ => inferInstanceAs (SampleableType (Vector UInt8 64))
  | .blake2bKey20 _ _ => inferInstanceAs (SampleableType (Vector UInt8 64))

end Oracle

/-- The four primitives as oracle queries, in any monad `m` that can query `Oracle.hashSpec`: each
evaluation of a primitive is one query at the corresponding point. -/
def Spec.Hashes.oracle {m : Type → Type} [HasQuery Oracle.hashSpec m] : Hashes m where
  query point := HasQuery.query (spec := Oracle.hashSpec) point

end Surface
