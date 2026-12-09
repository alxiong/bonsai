import ROM.Oblivious
import Bonsai.FCalls

/-!
# The three classes of points with a secret part

The instances of `ROM.SecretClass` for the key hops of the direct finish.

Plan: `fv/plans/proof-direct.md` (the game sequence, hops G−1 → G0, G0 → G1 and G1 → G2; direct
finish, key guesses).

- `key40Class`: the points of BLAKE2b with a 40-byte key. The secret part is the key. The honest
  points of the class are the two seed derivations, keyed by `K`.
- `seedClass S`: the points of the calls of F under the public seed `S` at an address of type 5
  (one-time secret) or 6 (FORS secret). The secret part is the payload. The honest points of the
  class are the derivations of the one-time and FORS secrets, with payload SK.seed.
- `key20Class`: the points of BLAKE2b with a 20-byte key. The secret part is the key. The honest
  points of the class are the randomizer and derived-sibling calls, keyed by SK.prf.

For the keyed primitives the class is all points of the primitive, so the secret part of a point
is read off its constructor. For F the class is defined by the encoding of `Bonsai/FCalls.lean`:
`Bonsai.secretCall S input` reads the address and the payload of a call of F under `S` at the
address of a secret from the input bytes, and `Bonsai.setPayload` replaces the payload.
-/

namespace ROM

open Surface Surface.Spec Surface.Oracle Bonsai

/-- The identity map of points. -/
def PointMap.id : PointMap where
  s i := i
  b i := i
  k40 k i := (k, i)
  k20 k i := (k, i)

/-! ## The keyed primitives -/

/-- **The points keyed by a 40-byte key.** The secret part is the key. -/
def key40Class : SecretClass (Vector UInt8 40) where
  sec
    | .blake2bKey40 k _ => some k
    | _ => none
  canon := { PointMap.id with k40 := fun _ i => (Vector.replicate 40 0, i) }
  force K := { PointMap.id with k40 := fun _ i => (K, i) }
  canon_inj := by
    intro s t t' ht ht' h
    cases t <;> cases t' <;> simp_all [PointMap.app]
  sec_force := by
    intro s t ht
    cases t <;> simp_all [PointMap.app]
  canon_force := by
    intro s t ht
    cases t <;> simp_all [PointMap.app]
  force_of_none := by
    intro s t ht
    cases t <;> simp_all [PointMap.app, PointMap.id]

/-- **The points keyed by a 20-byte key.** The secret part is the key. -/
def key20Class : SecretClass Node where
  sec
    | .blake2bKey20 k _ => some k
    | _ => none
  canon := { PointMap.id with k20 := fun _ i => (Vector.replicate 20 0, i) }
  force K := { PointMap.id with k20 := fun _ i => (K, i) }
  canon_inj := by
    intro s t t' ht ht' h
    cases t <;> cases t' <;> simp_all [PointMap.app]
  sec_force := by
    intro s t ht
    cases t <;> simp_all [PointMap.app]
  canon_force := by
    intro s t ht
    cases t <;> simp_all [PointMap.app]
  force_of_none := by
    intro s t ht
    cases t <;> simp_all [PointMap.app, PointMap.id]

/-! ## F at the addresses of secrets -/

/-- **The points of F under `S` at the addresses of secrets.** The secret part is the
payload. -/
def seedClass (S : Node) : SecretClass Node where
  sec
    | .blake2s i => (secretCall S i).map (·.2)
    | _ => none
  canon := { PointMap.id with s := setPayload S (Vector.replicate 20 0) }
  force X := { PointMap.id with s := setPayload S X }
  canon_inj := by
    intro s t t' ht ht' h
    cases t <;> cases t' <;> simp only [reduceCtorEq, Option.map_eq_some_iff] at ht ht'
    rename_i i i'
    simp only [PointMap.app, Point.blake2s.injEq] at h
    obtain ⟨⟨A, X⟩, hi, rfl⟩ := ht
    obtain ⟨⟨A', X'⟩, hi', hX⟩ := ht'
    simp only at hX
    subst hX
    rw [setPayload_of_secretCall hi, setPayload_of_secretCall hi'] at h
    obtain ⟨rfl, -⟩ := fBytes_inj h
    rw [(eq_of_secretCall hi).1, (eq_of_secretCall hi').1]
  sec_force := by
    intro s t ht
    cases t <;> simp only [Option.isSome_none, Bool.false_eq_true] at ht
    next i =>
      obtain ⟨⟨A, X⟩, hi⟩ := Option.isSome_iff_exists.mp (by simpa using ht)
      simp [PointMap.app, setPayload_of_secretCall hi, secretCall_fBytes,
        (eq_of_secretCall hi).2]
  canon_force := by
    intro s t ht
    cases t <;> simp only [Option.isSome_none, Bool.false_eq_true] at ht
    next i =>
      obtain ⟨⟨A, X⟩, hi⟩ := Option.isSome_iff_exists.mp (by simpa using ht)
      simp only [PointMap.app, setPayload_of_secretCall hi,
        setPayload_fBytes_of_secret S (eq_of_secretCall hi).2]
  force_of_none := by
    intro s t ht
    cases t <;> try rfl
    next i =>
      simp only [Option.map_eq_none_iff] at ht
      simp only [PointMap.app, setPayload_of_none ht]

end ROM
