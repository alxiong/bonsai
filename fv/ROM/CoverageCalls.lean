import ROM.Digit
import Bonsai.MsgCalls

/-!
# A cache that settles `sign` holds the points of the first candidate

`Bonsai/MsgCalls.lean` says which message-dependent calls (the randomizer, the first digest
stage I and the digest D) the honest computations evaluate, for an arbitrary hash family. This
file has the statement about caches: a cache that settles `sign` holds the three points of
counter 0 (`sign_cached`, `sign_custody_cached`). `plans/proof-coverage.md` uses it with
`Bonsai.Coverage.msg_sign_custody` to say that a custody `sign` evaluates exactly these three
message-dependent points.

Plan: `fv/plans/proof-coverage.md` (B3).

The declarations of this file are in the namespace `ROM.Coverage`.
-/

open OracleSpec OracleComp

namespace ROM

open Surface Surface.Spec Surface.Oracle Surface.Games Bonsai Bonsai.Coverage

namespace Coverage

section First

/-- A primitive of the hash functions read from a cache returns the entry of the cache. -/
theorem query_ofCache (c : hashSpec.QueryCache) (point : Point) :
    (Hashes.ofCache c).query point = c point := by
  cases point <;> rfl

/-- Read from a cache: a `sign` that the cache settles finds in the cache the randomizer point of
counter 0, the point of its first digest stage and the point of its digest. It holds in both key
modes. -/
theorem sign_cached {c : hashSpec.QueryCache} {sk : SecretKey} {M : Bytes}
    {r : Option Signature} (h : sign (Hashes.ofCache c) sk M = some r) :
    ∃ (y x d : Vector UInt8 64),
      c (Call.randomizer sk.skPrf sk.S M 0).point = some y ∧
      c (Call.I (first20 y) sk.publicKey M).point = some x ∧
      c (Call.D (first20 y) sk.S x).point = some d := by
  unfold sign at h
  obtain ⟨_, hd, -⟩ := Option.bind_eq_some_iff.mp h
  unfold signDetail at hd
  obtain ⟨found, hfr, -⟩ := Option.bind_eq_some_iff.mp hd
  have hfr' : searchFrom (randomizerCandidate (Hashes.ofCache c) sk M) (4294967295 + 1) 0 =
      some found := hfr
  rw [searchFrom_option_succ] at hfr'
  obtain ⟨_, h0, -⟩ := Option.bind_eq_some_iff.mp hfr'
  unfold randomizerCandidate at h0
  obtain ⟨R, hR, h0⟩ := Option.bind_eq_some_iff.mp h0
  obtain ⟨D, hD, -⟩ := Option.bind_eq_some_iff.mp h0
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hR
  unfold messageDigest at hD
  obtain ⟨x, hx, hD⟩ := Option.bind_eq_some_iff.mp hD
  exact ⟨y, x, D, (query_ofCache c _).symm.trans hy, (query_ofCache c _).symm.trans hx,
    (query_ofCache c _).symm.trans hD⟩

/-- Read from a cache: a custody `sign` that the cache settles finds in the cache the randomizer
point of counter 0, the point of its first digest stage and the point of its digest. -/
theorem sign_custody_cached {c : hashSpec.QueryCache} {sk : SecretKey}
    (_hmode : sk.mode = .custody) {M : Bytes} {r : Option Signature}
    (h : sign (Hashes.ofCache c) sk M = some r) :
    ∃ (y x d : Vector UInt8 64),
      c (Call.randomizer sk.skPrf sk.S M 0).point = some y ∧
      c (Call.I (first20 y) sk.publicKey M).point = some x ∧
      c (Call.D (first20 y) sk.S x).point = some d :=
  sign_cached h

end First

end Coverage

end ROM
