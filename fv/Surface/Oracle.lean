import Surface.Spec.Hash
import VCVio.OracleComp.Constructions.SampleableType.Basic

/-!
# Random-oracle declaration

The four BLAKE2 oracles (idealized B6). This is the only file that introduces oracles.

Plan: `fv/plans/assumptions.md` (random-oracle declaration).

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
  blake2s input := HasQuery.query (spec := Oracle.hashSpec) (.blake2s input)
  blake2b input := HasQuery.query (spec := Oracle.hashSpec) (.blake2b input)
  blake2bKey40 key input := HasQuery.query (spec := Oracle.hashSpec) (.blake2bKey40 key input)
  blake2bKey20 key input := HasQuery.query (spec := Oracle.hashSpec) (.blake2bKey20 key input)

end Surface
