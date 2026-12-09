import Bonsai.Enc

/-!
# Calls of F as points

The encoding of a call of F under a public seed as a point of BLAKE2s, and its inverse.

Plan: `fv/plans/proof-direct.md` (the key hops; direct finish, preimages of a value whose honest
input is hidden; the hidden-input events); `fv/plans/roadblocks.md` (RB-R2).

- `fBytes S A X` are the input bytes of the call of F with public seed `S`, address `A` and
  payload `X`; they determine `A` and `X` (`fBytes_inj`).
- `cellOf S t` is the address and the payload of the call of F under `S` at the point `t`, if
  there is one. The decoder of `Bonsai.Enc` reads them from the input bytes, and the bytes are
  the encoding of that call: `cellOf_F`, `eq_of_cellOf`. The points of G and H are no calls of F
  (`cellOf_G`, `cellOf_H`).
- `IsCellPoint S t`: the point `t` is a call of F under `S`. It is decided by `cellOf`
  (`isCellPoint_iff`).
- `IsSecretAddr A`: the address has type 5 (one-time secret) or 6 (FORS secret).
  `secretCall S input` is `cellOf` at the point of BLAKE2s with the input bytes `input`,
  restricted to these addresses.
- `setPayload S X' input` replaces the payload of a call of F under `S` at the address of a
  secret by `X'` and leaves every other input.

Everything here is about byte strings and points. There is no oracle and no probability.
-/

namespace Bonsai

open Surface.Spec

/-! ## The encoding and its inverse -/

/-- The input bytes of the call of F with public seed `S`, address `A` and payload `X`. -/
def fBytes (S : Node) (A : Address) (X : Node) : Bytes :=
  S.toArray ++ zeros 44 ++ A.encode ++ X.toArray

theorem point_F (S : Node) (A : Address) (X : Node) :
    (Call.F S A X).point = .blake2s (fBytes S A X) := rfl

/-- **The call of F at a point.** The address and the payload of the call of F under the public
seed `S` at the point `t`, if there is one: the decoder of `Bonsai.Enc` reads them from the input
bytes of BLAKE2s, and the bytes are the encoding of that call. -/
def cellOf (S : Node) : Point → Option (Address × Node)
  | .blake2s i =>
    match Enc.decode S (.blake2s i) with
    | some (.F S' A X) => if S' = S ∧ fBytes S A X = i then some (A, X) else none
    | _ => none
  | _ => none

theorem cellOf_F (S : Node) (A : Address) (X : Node) :
    cellOf S (.blake2s (fBytes S A X)) = some (A, X) := by
  have h := Enc.decode_F S S A X
  rw [point_F] at h
  simp [cellOf, h]

theorem eq_of_cellOf {S : Node} {t : Point} {A : Address} {X : Node}
    (h : cellOf S t = some (A, X)) : t = .blake2s (fBytes S A X) := by
  unfold cellOf at h
  split at h
  · split at h
    · next S' A' X' _ =>
      split at h
      · next hc =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rw [hc.2]
      · cases h
    · cases h
  · cases h

/-- The point of a call of G is not the point of a call of F. -/
theorem cellOf_G (S : Node) (A : Address) (V : Node) (c : UInt32) :
    cellOf S (.blake2s (digitLabel ++ S.toArray ++ A.encode ++ V.toArray ++ be32 c)) = none := by
  have h := Enc.decode_G S S A V c
  simp only [Call.point] at h
  rw [cellOf, h]

/-- The point of a call of H is not the point of a call of F. -/
theorem cellOf_H (S : Node) (A : Address) (L R : Node) :
    cellOf S (.blake2s (S.toArray ++ zeros 44 ++ A.encode ++ L.toArray ++ R.toArray)) = none := by
  have h := Enc.decode_H S S A L R
  simp only [Call.point] at h
  rw [cellOf, h]

/-- The encoding of a call of F determines its address and its payload. -/
theorem fBytes_inj {S : Node} {A A' : Address} {X X' : Node}
    (h : fBytes S A X = fBytes S A' X') : A = A' ∧ X = X' := by
  have h' := cellOf_F S A X
  rw [h, cellOf_F] at h'
  exact Prod.mk.inj (Option.some.inj h').symm

/-- The point is a call of F under `S`. -/
def IsCellPoint (S : Node) (t : Point) : Prop := ∃ A X, t = .blake2s (fBytes S A X)

theorem isCellPoint_iff {S : Node} {t : Point} : IsCellPoint S t ↔ (cellOf S t).isSome := by
  constructor
  · rintro ⟨A, X, rfl⟩
    rw [cellOf_F]
    rfl
  · intro h
    obtain ⟨⟨A, X⟩, h⟩ := Option.isSome_iff_exists.mp h
    exact ⟨A, X, eq_of_cellOf h⟩

instance (S : Node) (t : Point) : Decidable (IsCellPoint S t) :=
  decidable_of_iff _ isCellPoint_iff.symm

theorem not_isCellPoint_of_cellOf {S : Node} {t : Point} (h : cellOf S t = none) :
    ¬ IsCellPoint S t := fun hc => by
  rw [isCellPoint_iff, h] at hc
  cases hc

/-! ## The addresses of secrets -/

/-- The addresses of the secrets: type 5 (one-time secret) and type 6 (FORS secret). -/
def IsSecretAddr (A : Address) : Prop := A.type = .otsSecret ∨ A.type = .forsSecret

instance : DecidablePred IsSecretAddr := fun A => by
  unfold IsSecretAddr
  infer_instance

/-- The address and the payload of the call of F under the public seed `S` at the address of a
secret whose input bytes are `input`, if there is one. -/
def secretCall (S : Node) (input : Bytes) : Option (Address × Node) :=
  (cellOf S (.blake2s input)).filter fun AX => IsSecretAddr AX.1

theorem secretCall_fBytes (S : Node) (A : Address) (X : Node) :
    secretCall S (fBytes S A X) = if IsSecretAddr A then some (A, X) else none := by
  simp [secretCall, cellOf_F, Option.filter]

theorem eq_of_secretCall {S : Node} {input : Bytes} {A : Address} {X : Node}
    (h : secretCall S input = some (A, X)) : input = fBytes S A X ∧ IsSecretAddr A := by
  obtain ⟨h, hA⟩ := Option.filter_eq_some_iff.mp h
  exact ⟨Point.blake2s.inj (eq_of_cellOf h), by simpa using hA⟩

theorem secretCall_G (S : Node) (A : Address) (V : Node) (c : UInt32) :
    secretCall S (digitLabel ++ S.toArray ++ A.encode ++ V.toArray ++ be32 c) = none := by
  rw [secretCall, cellOf_G]
  rfl

theorem secretCall_H (S : Node) (A : Address) (L R : Node) :
    secretCall S (S.toArray ++ zeros 44 ++ A.encode ++ L.toArray ++ R.toArray) = none := by
  rw [secretCall, cellOf_H]
  rfl

/-! ## Replacing the payload -/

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

end Bonsai
