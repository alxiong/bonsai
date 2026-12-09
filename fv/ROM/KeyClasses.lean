import ROM.Oblivious
import Bonsai.Enc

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
is read off its constructor. For F the class is defined by the encoding: `secretCall S input`
reads the address and the payload from the input bytes of BLAKE2s with the decoder of
`Bonsai.Enc` and checks that the bytes are the encoding of that call.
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

/-- The input bytes of the call of F with public seed `S`, address `A` and payload `X`. -/
def fBytes (S : Node) (A : Address) (X : Node) : Bytes :=
  S.toArray ++ zeros 44 ++ A.encode ++ X.toArray

theorem point_F (S : Node) (A : Address) (X : Node) :
    (Call.F S A X).point = .blake2s (fBytes S A X) := rfl

/-- The addresses of the secrets: type 5 (one-time secret) and type 6 (FORS secret). -/
def IsSecretAddr (A : Address) : Prop := A.type = .otsSecret ∨ A.type = .forsSecret

instance : DecidablePred IsSecretAddr := fun A => by
  unfold IsSecretAddr
  infer_instance

/-- The address and the payload of the call of F under the public seed `S` at the address of a
secret whose input bytes are `input`, if there is one. -/
def secretCall (S : Node) (input : Bytes) : Option (Address × Node) :=
  match Enc.decode S (.blake2s input) with
  | some (.F S' A X) =>
    if S' = S ∧ IsSecretAddr A ∧ fBytes S A X = input then some (A, X) else none
  | _ => none

theorem secretCall_fBytes (S : Node) (A : Address) (X : Node) :
    secretCall S (fBytes S A X) = if IsSecretAddr A then some (A, X) else none := by
  have h := Enc.decode_F S S A X
  rw [point_F] at h
  simp [secretCall, h]

theorem eq_of_secretCall {S : Node} {input : Bytes} {A : Address} {X : Node}
    (h : secretCall S input = some (A, X)) : input = fBytes S A X ∧ IsSecretAddr A := by
  unfold secretCall at h
  split at h
  · next S' A' X' _ =>
    split at h
    · next hc =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨hc.2.2.symm, hc.2.1⟩
    · cases h
  · cases h

/-- The encoding of a call of F determines its address and its payload. -/
theorem fBytes_inj {S : Node} {A A' : Address} {X X' : Node}
    (h : fBytes S A X = fBytes S A' X') : A = A' ∧ X = X' := by
  have h₁ := Enc.decode_F S S A X
  have h₂ := Enc.decode_F S S A' X'
  rw [point_F] at h₁ h₂
  rw [h, h₂] at h₁
  injection h₁ with h₁
  injection h₁ with _ hA hX
  exact ⟨hA.symm, hX.symm⟩

/-- The input bytes with the payload replaced by `X'`, for the calls of F under `S` at the
address of a secret. Other inputs are unchanged. -/
def setPayload (S : Node) (X' : Node) (input : Bytes) : Bytes :=
  match secretCall S input with
  | some (A, _) => fBytes S A X'
  | none => input

theorem setPayload_of_secretCall {S : Node} {input : Bytes} {A : Address} {X : Node}
    (h : secretCall S input = some (A, X)) (X' : Node) : setPayload S X' input = fBytes S A X' := by
  simp [setPayload, h]

theorem setPayload_of_none {S : Node} {input : Bytes} (h : secretCall S input = none)
    (X' : Node) : setPayload S X' input = input := by
  simp [setPayload, h]

/-- Setting the payload of F at the address of a secret. -/
theorem setPayload_fBytes_of_secret (S : Node) {A : Address} (hA : IsSecretAddr A) (X X' : Node) :
    setPayload S X' (fBytes S A X) = fBytes S A X' :=
  setPayload_of_secretCall (X := X) (by simp [secretCall_fBytes, hA]) X'

/-- Setting the payload leaves F at the other addresses. -/
theorem setPayload_fBytes_of_not_secret (S : Node) {A : Address} (hA : ¬ IsSecretAddr A)
    (X X' : Node) : setPayload S X' (fBytes S A X) = fBytes S A X :=
  setPayload_of_none (by simp [secretCall_fBytes, hA]) X'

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
