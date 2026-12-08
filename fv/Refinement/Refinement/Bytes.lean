import Aeneas

/-!
# Bytes

Conversions between the byte types of the Aeneas model and the byte types of `Surface`:

- `byte`, `ofByte`: `Aeneas.Std.U8` and `UInt8`, which hold the same 8-bit vector.
- `ofList`, `ofSlice`, `ofArray`: a Rust byte sequence (`List U8`, `&[u8]`, `[u8; n]`) as an
  `Array UInt8`.
- `ofArrays`, `ofSlices`: the concatenation of a sequence of byte arrays or byte slices.
- `toArray`: a `Vector UInt8 m` as a Rust `[u8; n]`, for `m = n`.

Every refinement lemma states its byte arguments through these functions.
-/

namespace Refinement.Bytes

open Aeneas.Std (U8 Usize Slice)

/-- A Rust `u8` as a `UInt8`. -/
def byte (x : U8) : UInt8 := UInt8.ofBitVec x.bv

/-- A `UInt8` as a Rust `u8`. -/
def ofByte (b : UInt8) : U8 := ⟨b.toBitVec⟩

/-- A list of Rust bytes as an `Array UInt8`. -/
def ofList (l : List U8) : Array UInt8 := (l.map byte).toArray

/-- A Rust byte slice as an `Array UInt8`. -/
def ofSlice (s : Slice U8) : Array UInt8 := ofList s.val

/-- A Rust byte array as an `Array UInt8`. -/
def ofArray {n : Usize} (a : Aeneas.Std.Array U8 n) : Array UInt8 := ofList a.val

/-- The concatenation of a list of Rust byte arrays. -/
def ofArrays {n : Usize} (l : List (Aeneas.Std.Array U8 n)) : Array UInt8 :=
  ofList (l.flatMap Aeneas.Std.Array.val)

/-- The concatenation of a list of Rust byte slices. -/
def ofSlices (l : List (Slice U8)) : Array UInt8 := ofList (l.flatMap Slice.val)

/-- A `Vector UInt8 m` as a Rust `[u8; n]`, for `m = n`. -/
def toArray {n : Usize} {m : Nat} (v : Vector UInt8 m) (h : m = n.val) :
    Aeneas.Std.Array U8 n :=
  Aeneas.Std.Array.from (v.toList.map ofByte) (by simp [h])

@[simp] theorem byte_ofByte (b : UInt8) : byte (ofByte b) = b := rfl

@[simp] theorem ofByte_byte (x : U8) : ofByte (byte x) = x := rfl

theorem byte_injective : Function.Injective byte := fun x y h => by
  rw [← ofByte_byte x, h, ofByte_byte]

@[simp] theorem ofByte_comp_byte : ofByte ∘ byte = id := rfl

@[simp] theorem byte_comp_ofByte : byte ∘ ofByte = id := rfl

@[simp] theorem size_ofList (l : List U8) : (ofList l).size = l.length := by
  simp [ofList]

@[simp] theorem toList_ofList (l : List U8) : (ofList l).toList = l.map byte := by
  simp [ofList]

@[simp] theorem ofList_append (a b : List U8) : ofList (a ++ b) = ofList a ++ ofList b := by
  simp [ofList]

@[simp] theorem size_ofSlice (s : Slice U8) : (ofSlice s).size = s.length := by
  simp [ofSlice]

@[simp] theorem size_ofArray {n : Usize} (a : Aeneas.Std.Array U8 n) :
    (ofArray a).size = n.val := by
  simp [ofArray]

@[simp] theorem toArray_val {n : Usize} {m : Nat} (v : Vector UInt8 m) (h : m = n.val) :
    (toArray v h).val = v.toList.map ofByte := by
  simp [toArray]

/-- `ofArray` undoes `toArray`. -/
@[simp] theorem ofArray_toArray {n : Usize} {m : Nat} (v : Vector UInt8 m) (h : m = n.val) :
    ofArray (toArray v h) = v.toArray := by
  simp [ofArray, ofList, List.map_map, Vector.toList]

/-- `toArray` undoes `ofArray`. -/
@[simp] theorem toArray_ofArray {n : Usize} (a : Aeneas.Std.Array U8 n) :
    toArray ⟨ofArray a, size_ofArray a⟩ rfl = a := by
  rw [Aeneas.Std.Array.eq_iff]
  simp [ofArray, ofList, List.map_map]

end Refinement.Bytes
