import Surface.Spec.Hash
import Mathlib.Data.Set.Operations
import Roadmap.Attr

/-!
# Encodings and one-time use

ENC1 to ENC4, OTS1 and OTS2.

Plan: `fv/plans/lemmas.md` (encodings and one-time use).

This file covers ENC1, ENC2 with R1, ENC3 except the cached seed-block state, and the tweak part
of ENC4.

* ENC1: `Address.encode` is injective and 22 bytes long (`address_encode_injective`,
  `address_encode_size`), with the sizes and injectivity of the encodings it uses.
* ENC2 / R1: `decode S` reads an oracle point back into a call, relative to the public seed `S`.
  `decode_point` is the round trip `decode S c.point = some c` for every call `c` with
  `Decodable S c`. `Decodable S` holds for every call of the key with public seed `S`
  (`OfSeed S`), and for every call other than a T call with another seed when
  `S.toArray ≠ messageLabel`. `point_injOn`, `point_injOn_ofSeed` and `point_inj` give
  injectivity of `Call.point`. `T_point_eq_I` shows that a T call whose public seed is the
  message label shares its point with an I call. `blake2s_of_decode_G` shows that a point that
  decodes to a digit-hash call is a point of BLAKE2s, relative to every public seed; `Returns`
  states a property of every value that a reader returns.
* ENC3: the input sizes of the ten calls (`F_size` to `sibling_size`, `parameterBlock_size`) and
  the first block of F, H and T (`F_firstBlock`, `H_firstBlock`, `T_firstBlock`).
* ENC4 (tweaks only): `tweak` is the role and address of the five calls that take an address;
  equal points give equal tweaks (`tweak_eq_of_point_eq`).

The decoder works on the byte list of the input. It splits by primitive, then by input length or
leading bytes, as listed in spec section 3:

* BLAKE2s-256: F, G and H by length (106, 86, 126 bytes).
* Unkeyed BLAKE2b-512: P by equality with `parameterBlock`; D by length 128 and the digest label;
  otherwise T if the input begins with `S` and 108 zero bytes, else I if it begins with the
  message label.
* BLAKE2b-512 keyed by 40 bytes: seed derivation.
* BLAKE2b-512 keyed by 20 bytes: derived sibling if the derived sibling label follows the first
  20 bytes and an address ends the input, else randomizer.
-/

namespace Bonsai.Enc

open Surface.Spec

/-! ## Readers -/

/-- A reader of a prefix of a byte list: the value and the remaining bytes, or `none`. -/
abbrev Reader := StateT (List UInt8) Option

namespace Reader

/-- One byte. -/
def byte : Reader UInt8 := fun l =>
  match l with
  | [] => none
  | b :: r => some (b, r)

/-- The next `n` bytes. -/
def take (n : Nat) : Reader (List UInt8) := fun l =>
  if n ≤ l.length then some (l.take n, l.drop n) else none

/-- The next `n` bytes as a vector. -/
def vec (n : Nat) : Reader (Vector UInt8 n) := fun l =>
  if h : n ≤ l.length then
    some (⟨(l.take n).toArray, by simp only [List.size_toArray, List.length_take]; omega⟩,
      l.drop n)
  else none

/-- The next 20 bytes as a node. -/
def node : Reader Node := vec 20

/-- The bytes `p` exactly. -/
def lit (p : List UInt8) : Reader Unit := fun l =>
  if l.take p.length = p then some ((), l.drop p.length) else none

/-- All remaining bytes. -/
def rest : Reader (List UInt8) := fun l => some (l, [])

/-- All remaining bytes but the last `n`. -/
def initial (n : Nat) : Reader (List UInt8) := fun l =>
  if n ≤ l.length then some (l.take (l.length - n), l.drop (l.length - n)) else none

/-- The number with big-endian bytes `l`. -/
def ofBE (l : List UInt8) : Nat := l.foldl (fun acc b => 256 * acc + b.toNat) 0

/-- A big-endian 32-bit word. -/
def word32 : Reader UInt32 := do
  let v ← take 4
  pure (ofBE v).toUInt32

/-- A big-endian 64-bit word. -/
def word64 : Reader UInt64 := do
  let v ← take 8
  pure (ofBE v).toUInt64

/-- `n` nodes. -/
def nodesN : Nat → Reader (List Node)
  | 0 => pure []
  | n + 1 => do
    let v ← node
    let vs ← nodesN n
    pure (v :: vs)

/-- As many whole nodes as the remaining length holds. -/
def nodes : Reader (Array Node) := fun l =>
  (nodesN (l.length / 20) l).map fun (vs, r) => (vs.toArray, r)

/-- The value of `p` on `l` if `p` reads all of `l`. -/
def run {α : Type} (p : Reader α) (l : List UInt8) : Option α :=
  match p l with
  | some (a, []) => some a
  | _ => none

end Reader

/-! ## Decoding the fields -/

/-- The address type with type number `b`. -/
def addrTypeOfByte (b : UInt8) : Option AddrType :=
  if b = 0 then some .chain
  else if b = 1 then some .otsPublicKey
  else if b = 2 then some .tree
  else if b = 3 then some .fors
  else if b = 4 then some .forsRoots
  else if b = 5 then some .otsSecret
  else if b = 6 then some .forsSecret
  else none

/-- The mode with mode byte `b`. -/
def modeOfByte (b : UInt8) : Option Mode :=
  if b = 0 then some .regular else if b = 1 then some .custody else none

/-- The seed role with role byte `b`. -/
def seedRoleOfByte (b : UInt8) : Option SeedRole :=
  if b = 0 then some .seed else if b = 1 then some .prf else none

namespace Reader

/-- One byte read by `f`. -/
def byteWith {α : Type} (f : UInt8 → Option α) : Reader α := fun l =>
  match l with
  | [] => none
  | b :: r => (f b).map (·, r)

/-- A 22-byte address. -/
def address : Reader Address := do
  let layer ← byte
  let tree ← word64
  let type ← byteWith addrTypeOfByte
  let a ← word32
  let b ← word32
  let c ← word32
  pure { layer, tree, type, a, b, c }

end Reader

open Reader

/-! ## Decoding the calls -/

/-- F: `S`, 44 zero bytes, an address and a node. -/
def parseF : Reader Call := do
  let S ← node
  lit (zeros 44).toList
  let A ← address
  let X ← node
  pure (.F S A X)

/-- G: the digit label, `S`, an address, a node and a counter. -/
def parseG : Reader Call := do
  lit digitLabel.toList
  let S ← node
  let A ← address
  let V ← node
  let c ← word32
  pure (.G S A V c)

/-- H: `S`, 44 zero bytes, an address and two nodes. -/
def parseH : Reader Call := do
  let S ← node
  lit (zeros 44).toList
  let A ← address
  let L ← node
  let R ← node
  pure (.H S A L R)

/-- T with public seed `S`: `S`, 108 zero bytes, an address and the nodes. -/
def parseT (S : Node) : Reader Call := do
  lit S.toArray.toList
  lit (zeros 108).toList
  let A ← address
  let X ← nodes
  pure (.T S A X)

/-- I: the message label, `R`, the public key and the message. -/
def parseI : Reader Call := do
  lit messageLabel.toList
  let R ← node
  let pkS ← node
  let root ← node
  let M ← rest
  pure (.I R { S := pkS, root } M.toArray)

/-- D: the digest label, `R`, `S`, the first stage and four zero bytes. -/
def parseD : Reader Call := do
  lit digestLabel.toList
  let R ← node
  let S ← node
  let digestI ← vec 64
  lit (zeros 4).toList
  pure (.D R S digestI)

/-- Seed derivation under the key `K`: the key label, the mode and role bytes and the parameter
hash. -/
def parseSeed (K : Vector UInt8 40) : Reader Call := do
  lit keyLabel.toList
  let mode ← byteWith modeOfByte
  let role ← byteWith seedRoleOfByte
  let hashP ← vec 64
  pure (.seed K mode role hashP)

/-- Randomizer under the key `prf`: `S`, the message label, the message and a counter. -/
def parseRandomizer (prf : Node) : Reader Call := do
  let S ← node
  lit messageLabel.toList
  let M ← initial 4
  let c ← word32
  pure (.randomizer prf S M.toArray c)

/-- Derived sibling under the key `prf`: `S`, the derived sibling label and an address. -/
def parseSibling (prf : Node) : Reader Call := do
  let S ← node
  lit siblingLabel.toList
  let A ← address
  pure (.sibling prf S A)

/-- The decoder of unkeyed BLAKE2b-512 inputs, relative to the public seed `S`. -/
def decodeBlake2b (S : Node) (l : List UInt8) : Option Call :=
  if l = parameterBlock.toList then some .paramHash
  else if l.length = 128 ∧ l.take 20 = digestLabel.toList then parseD.run l
  else (parseT S).run l <|> parseI.run l

/-- **Decoder** (ENC2, R1): the call that evaluates a point, relative to the public seed `S`. -/
def decode (S : Node) : Point → Option Call
  | .blake2s input =>
    let l := input.toList
    if l.length = 106 then parseF.run l
    else if l.length = 86 then parseG.run l
    else if l.length = 126 then parseH.run l
    else none
  | .blake2b input => decodeBlake2b S input.toList
  | .blake2bKey40 K input => (parseSeed K).run input.toList
  | .blake2bKey20 prf input =>
    let l := input.toList
    (parseSibling prf).run l <|> (parseRandomizer prf).run l

/-! ## Sizes of the encodings (ENC1, ENC3) -/

@[simp] theorem be32_size (x : UInt32) : (be32 x).size = 4 := rfl

@[simp] theorem be64_size (x : UInt64) : (be64 x).size = 8 := rfl

@[simp] theorem zeros_size (n : Nat) : (zeros n).size = n := by simp [zeros]

@[simp] theorem messageLabel_size : messageLabel.size = 20 := by decide

@[simp] theorem digestLabel_size : digestLabel.size = 20 := by decide

@[simp] theorem digitLabel_size : digitLabel.size = 20 := by decide

@[simp] theorem siblingLabel_size : siblingLabel.size = 27 := by decide

@[simp] theorem keyLabel_size : keyLabel.size = 19 := by decide

set_option maxRecDepth 4000 in
/-- The parameter block P is 182 bytes (ENC3). -/
@[simp] theorem parameterBlock_size : parameterBlock.size = 182 := by decide

/-- `concatNodes` of `k` nodes is `20·k` bytes. -/
@[simp] theorem concatNodes_size (X : Array Node) : (concatNodes X).size = 20 * X.size := by
  rw [← Array.length_toList]
  simp [concatNodes, List.map_const', List.sum_replicate_nat, Nat.mul_comm]

/-- ENC1: an address is 22 bytes. -/
@[simp] theorem address_encode_size (A : Address) : A.encode.size = 22 := by
  simp [Address.encode]

/-! ## Reading -/

namespace Reader

variable {α β : Type}

theorem bind_apply {p : Reader α} {f : α → Reader β} {l r : List UInt8} {a : α}
    (h : p l = some (a, r)) : (p >>= f) l = f a r := by
  simp [bind, StateT.bind, h]

theorem bind_none {p : Reader α} {f : α → Reader β} {l : List UInt8} (h : p l = none) :
    (p >>= f) l = none := by
  simp [bind, StateT.bind, h]

@[simp] theorem pure_apply (a : α) (l : List UInt8) : (pure a : Reader α) l = some (a, l) := rfl

theorem run_eq {p : Reader α} {l : List UInt8} {a : α} (h : p (l ++ []) = some (a, [])) :
    run p l = some a := by
  simp only [List.append_nil] at h
  simp [run, h]

@[simp] theorem byte_bind (f : UInt8 → Reader β) (b : UInt8) (r : List UInt8) :
    (byte >>= f) (b :: r) = f b r := bind_apply rfl

theorem byteWith_bind (g : UInt8 → Option α) (f : α → Reader β) {b : UInt8} {a : α}
    (h : g b = some a) (r : List UInt8) : (byteWith g >>= f) (b :: r) = f a r :=
  bind_apply (by simp [byteWith, h])

theorem vec_apply {n : Nat} (v : Vector UInt8 n) (r : List UInt8) :
    vec n (v.toArray.toList ++ r) = some (v, r) := by
  have hv : v.toArray.toList.length = n := by simp
  simp only [vec, List.length_append, hv, Nat.le_add_right, ↓reduceDIte, List.take_left' hv,
    List.drop_left' hv]

@[simp] theorem vec_bind {n : Nat} (f : Vector UInt8 n → Reader β) (v : Vector UInt8 n)
    (r : List UInt8) : (vec n >>= f) (v.toArray.toList ++ r) = f v r :=
  bind_apply (vec_apply v r)

@[simp] theorem node_bind (f : Node → Reader β) (v : Node) (r : List UInt8) :
    (node >>= f) (v.toArray.toList ++ r) = f v r :=
  bind_apply (vec_apply v r)

theorem lit_apply (p r : List UInt8) : lit p (p ++ r) = some ((), r) := by
  simp [lit]

@[simp] theorem lit_bind (f : Unit → Reader β) (p r : List UInt8) :
    (lit p >>= f) (p ++ r) = f () r :=
  bind_apply (lit_apply p r)

/-- `lit p` fails on a list that begins with `q` when `q` is no longer than `p` and is not a
prefix of `p`. -/
theorem lit_none {p q : List UInt8} (r : List UInt8) (hq : q.length ≤ p.length)
    (h : p.take q.length ≠ q) : lit p (q ++ r) = none := by
  simp only [lit]
  split
  · rename_i heq
    refine absurd ?_ h
    rw [← heq, List.take_take, Nat.min_eq_left hq, List.take_left' rfl]
  · rfl

@[simp] theorem rest_bind (f : List UInt8 → Reader β) (l : List UInt8) :
    (rest >>= f) l = f l [] :=
  bind_apply rfl

@[simp] theorem initial_bind {n : Nat} (f : List UInt8 → Reader β) (p r : List UInt8)
    (h : r.length = n) : (initial n >>= f) (p ++ r) = f p r := by
  refine bind_apply ?_
  simp [initial, h]

theorem word32_apply (x : UInt32) (r : List UInt8) :
    word32 ((be32 x).toList ++ r) = some (x, r) := by
  simp [word32, take, be32, ofBE, bind, StateT.bind, pure, StateT.pure]
  apply UInt32.toNat_inj.mp
  have := x.toNat_lt_size
  simp [Nat.shiftRight_eq_div_pow, UInt32.size] at *
  omega

@[simp] theorem word32_bind (f : UInt32 → Reader β) (x : UInt32) (r : List UInt8) :
    (word32 >>= f) ((be32 x).toList ++ r) = f x r :=
  bind_apply (word32_apply x r)

theorem word64_apply (x : UInt64) (r : List UInt8) :
    word64 ((be64 x).toList ++ r) = some (x, r) := by
  simp [word64, take, be64, ofBE, bind, StateT.bind, pure, StateT.pure]
  apply UInt64.toNat_inj.mp
  have := x.toNat_lt_size
  simp [Nat.shiftRight_eq_div_pow, UInt64.size] at *
  omega

@[simp] theorem word64_bind (f : UInt64 → Reader β) (x : UInt64) (r : List UInt8) :
    (word64 >>= f) ((be64 x).toList ++ r) = f x r :=
  bind_apply (word64_apply x r)

end Reader

theorem addrTypeOfByte_byte (t : AddrType) : addrTypeOfByte t.byte = some t := by
  cases t <;> decide

theorem modeOfByte_byte (mode : Mode) : modeOfByte mode.byte = some mode := by
  cases mode <;> decide

theorem seedRoleOfByte_byte (role : SeedRole) : seedRoleOfByte role.byte = some role := by
  cases role <;> decide

namespace Reader

theorem address_apply (A : Address) (r : List UInt8) :
    address (A.encode.toList ++ r) = some (A, r) := by
  simp only [Address.encode, Array.toList_append, List.append_assoc, address]
  simp only [List.cons_append, List.nil_append, byte_bind, word64_bind]
  rw [byteWith_bind _ _ (addrTypeOfByte_byte A.type)]
  simp only [word32_bind, pure_apply]

@[simp] theorem address_bind {β : Type} (f : Address → Reader β) (A : Address) (r : List UInt8) :
    (address >>= f) (A.encode.toList ++ r) = f A r :=
  bind_apply (address_apply A r)

end Reader

namespace Reader

theorem nodesN_apply (X : List Node) (r : List UInt8) :
    nodesN X.length (X.flatMap (fun v => v.toArray.toList) ++ r) = some (X, r) := by
  induction X with
  | nil => rfl
  | cons v X ih =>
    simp only [nodesN, List.length_cons, List.flatMap_cons, List.append_assoc, node_bind]
    rw [bind_apply ih]
    rfl

@[simp] theorem nodes_bind {β : Type} (f : Array Node → Reader β) (X : Array Node) :
    (nodes >>= f) ((concatNodes X).toList ++ []) = f X [] := by
  refine bind_apply ?_
  have hl : ((concatNodes X).toList ++ []).length / 20 = X.toList.length := by simp
  simp only [nodes, hl]
  simp only [concatNodes, Array.toList_flatMap, nodesN_apply, Option.map_some]

end Reader

/-! ## The round trip (ENC2, R1) -/

theorem decode_F (S S' : Node) (A : Address) (X : Node) :
    decode S (Call.F S' A X).point = some (.F S' A X) := by
  have hl : (S'.toArray ++ zeros 44 ++ A.encode ++ X.toArray).toList.length = 106 := by simp
  simp only [decode, Call.point, hl, ↓reduceIte]
  apply run_eq
  simp only [Array.toList_append, List.append_assoc, parseF, node_bind, lit_bind, address_bind,
    pure_apply]

theorem decode_G (S S' : Node) (A : Address) (V : Node) (c : UInt32) :
    decode S (Call.G S' A V c).point = some (.G S' A V c) := by
  have hl : (digitLabel ++ S'.toArray ++ A.encode ++ V.toArray ++ be32 c).toList.length = 86 := by
    simp
  simp only [decode, Call.point, hl, Nat.reduceEqDiff, ↓reduceIte]
  apply run_eq
  simp only [Array.toList_append, List.append_assoc, parseG, node_bind, lit_bind, address_bind,
    word32_bind, pure_apply]

theorem decode_H (S S' : Node) (A : Address) (L R : Node) :
    decode S (Call.H S' A L R).point = some (.H S' A L R) := by
  have hl : (S'.toArray ++ zeros 44 ++ A.encode ++ L.toArray ++ R.toArray).toList.length = 126 := by
    simp
  simp only [decode, Call.point, hl, Nat.reduceEqDiff, ↓reduceIte]
  apply run_eq
  simp only [Array.toList_append, List.append_assoc, parseH, node_bind, lit_bind, address_bind,
    pure_apply]

theorem decode_T (S : Node) (A : Address) (X : Array Node) :
    decode S (Call.T S A X).point = some (.T S A X) := by
  have hl : (S.toArray ++ zeros 108 ++ A.encode ++ concatNodes X).toList.length
      = 150 + 20 * X.size := by
    simp; omega
  have hP : (S.toArray ++ zeros 108 ++ A.encode ++ concatNodes X).toList
      ≠ parameterBlock.toList := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  have hD : ¬ ((S.toArray ++ zeros 108 ++ A.encode ++ concatNodes X).toList.length = 128 ∧
      (S.toArray ++ zeros 108 ++ A.encode ++ concatNodes X).toList.take 20 = digestLabel.toList) := by
    rw [hl]; omega
  simp only [decode, Call.point, decodeBlake2b, hP, hD, ↓reduceIte]
  rw [run_eq]
  · rfl
  simp only [Array.toList_append, List.append_assoc, parseT, lit_bind, address_bind, nodes_bind,
    pure_apply]

theorem decode_paramHash (S : Node) : decode S Call.paramHash.point = some .paramHash := by
  simp [decode, Call.point, decodeBlake2b]

theorem decode_D (S R S' : Node) (digestI : Vector UInt8 64) :
    decode S (Call.D R S' digestI).point = some (.D R S' digestI) := by
  have hl : (digestLabel ++ R.toArray ++ S'.toArray ++ digestI.toArray ++ zeros 4).toList.length
      = 128 := by
    simp
  have hP : (digestLabel ++ R.toArray ++ S'.toArray ++ digestI.toArray ++ zeros 4).toList
      ≠ parameterBlock.toList := by
    intro h
    have := congrArg List.length h
    simp at this
  have hD : (digestLabel ++ R.toArray ++ S'.toArray ++ digestI.toArray ++ zeros 4).toList.take 20
      = digestLabel.toList := by
    simp only [Array.toList_append, List.append_assoc]
    exact List.take_left' (by simp)
  simp only [decode, Call.point, decodeBlake2b, hP, hl, hD, and_self, ↓reduceIte]
  apply run_eq
  simp only [Array.toList_append, List.append_assoc, parseD, node_bind, lit_bind, vec_bind,
    pure_apply]

theorem decode_seed (S : Node) (K : Vector UInt8 40) (mode : Mode) (role : SeedRole)
    (hashP : Vector UInt8 64) :
    decode S (Call.seed K mode role hashP).point = some (.seed K mode role hashP) := by
  simp only [decode, Call.point]
  apply run_eq
  simp only [Array.toList_append, List.append_assoc, parseSeed, lit_bind, List.cons_append,
    List.nil_append]
  rw [byteWith_bind _ _ (modeOfByte_byte mode), byteWith_bind _ _ (seedRoleOfByte_byte role)]
  simp only [vec_bind, pure_apply]

theorem Reader.run_none {α : Type} {p : Reader α} {l : List UInt8} (h : p l = none) :
    run p l = none := by
  simp [run, h]

theorem decode_sibling (S prf S' : Node) (A : Address) :
    decode S (Call.sibling prf S' A).point = some (.sibling prf S' A) := by
  simp only [decode, Call.point]
  rw [run_eq]
  · rfl
  simp only [Array.toList_append, List.append_assoc, parseSibling, node_bind, lit_bind,
    address_bind, pure_apply]

theorem decode_randomizer (S prf S' : Node) (M : Bytes) (c : UInt32) :
    decode S (Call.randomizer prf S' M c).point = some (.randomizer prf S' M c) := by
  simp only [decode, Call.point]
  rw [run_none, run_eq]
  · rfl
  · simp only [Array.toList_append, List.append_assoc, parseRandomizer, node_bind, lit_bind]
    rw [initial_bind _ _ _ (by simp)]
    simp only [word32_bind, pure_apply, Array.toArray_toList]
  · simp only [Array.toList_append, List.append_assoc, parseSibling, node_bind]
    exact bind_none (lit_none _ (by simp) (by decide))

/-- An I input never reads as a T input of public seed `S` when the public key of I has seed `S`
or `S` is not the message label. -/
theorem parseT_run_I (S R : Node) (pk : PublicKey) (M : Bytes)
    (h : pk.S = S ∨ S.toArray ≠ messageLabel) :
    (parseT S).run (messageLabel ++ R.toArray ++ pk.encode ++ M).toList = none := by
  apply run_none
  simp only [PublicKey.encode, Array.toList_append, List.append_assoc, parseT]
  by_cases hS : S.toArray.toList = messageLabel.toList
  · have hpk : pk.S = S := h.resolve_right fun h' => h' (Array.toList_inj.mp hS)
    rw [← hS, lit_bind, hpk, ← List.append_assoc]
    refine bind_none (lit_none _ (by simp) ?_)
    intro h0
    have hl : (R.toArray.toList ++ S.toArray.toList).length = 40 := by simp
    have h1 := congrArg (List.drop 20) h0
    rw [hl, List.drop_left' (by simp), hS] at h1
    simp [zeros] at h1
    exact absurd h1 (by decide)
  · refine bind_none (lit_none _ (by simp) ?_)
    rw [List.take_of_length_le (by simp)]
    exact hS

set_option maxRecDepth 4000 in
theorem parameterBlock_take_ne : parameterBlock.toList.take 20 ≠ messageLabel.toList := by
  decide

theorem decode_I (S R : Node) (pk : PublicKey) (M : Bytes)
    (h : pk.S = S ∨ S.toArray ≠ messageLabel) :
    decode S (Call.I R pk M).point = some (.I R pk M) := by
  have hP : (messageLabel ++ R.toArray ++ pk.encode ++ M).toList ≠ parameterBlock.toList := by
    intro h0
    have h1 := congrArg (List.take 20) h0
    simp only [Array.toList_append, List.append_assoc] at h1
    rw [List.take_left' (by simp)] at h1
    exact parameterBlock_take_ne h1.symm
  have hD : ¬ ((messageLabel ++ R.toArray ++ pk.encode ++ M).toList.length = 128 ∧
      (messageLabel ++ R.toArray ++ pk.encode ++ M).toList.take 20 = digestLabel.toList) := by
    rintro ⟨-, h1⟩
    simp only [Array.toList_append, List.append_assoc] at h1
    rw [List.take_left' (by simp)] at h1
    exact absurd h1 (by decide)
  simp only [decode, Call.point, decodeBlake2b, hP, hD, ↓reduceIte, parseT_run_I S R pk M h]
  rw [run_eq]
  · rfl
  simp only [PublicKey.encode, Array.toList_append, List.append_assoc, parseI, lit_bind,
    node_bind, rest_bind, pure_apply, List.append_nil, Array.toArray_toList]

/-! ## Injectivity (ENC1, ENC2, R1) -/

/-- The calls that `decode S` reads back from their points: every call except a T call whose
public seed is not `S`, and except an I call whose public key has a seed other than `S` when `S`
is the message label. -/
def Decodable (S : Node) : Call → Prop
  | .T S' _ _ => S' = S
  | .I _ pk _ => pk.S = S ∨ S.toArray ≠ messageLabel
  | _ => True

/-- The calls of the key with public seed `S`: every call that has a public seed has `S`, and the
public key of I has seed `S`. -/
def OfSeed (S : Node) : Call → Prop
  | .F S' _ _ => S' = S
  | .G S' _ _ _ => S' = S
  | .H S' _ _ _ => S' = S
  | .T S' _ _ => S' = S
  | .I _ pk _ => pk.S = S
  | .D _ S' _ => S' = S
  | .paramHash => True
  | .seed .. => True
  | .randomizer _ S' _ _ => S' = S
  | .sibling _ S' _ => S' = S

theorem decodable_of_ofSeed {S : Node} {c : Call} (h : OfSeed S c) : Decodable S c := by
  cases c <;> simp_all [OfSeed, Decodable]

/-- When `S` is not the message label, every call other than a T call with another public seed
is decodable. -/
theorem decodable_of_ne_messageLabel {S : Node} {c : Call} (hS : S.toArray ≠ messageLabel)
    (hT : ∀ S' A X, c = .T S' A X → S' = S) : Decodable S c := by
  cases c <;> simp_all [Decodable]

/-- **Round trip** (ENC2, R1): `decode S` reads every decodable call back from its point. -/
@[roadmap "R1"]
theorem decode_point (S : Node) (c : Call) (h : Decodable S c) : decode S c.point = some c := by
  cases c with
  | F S' A X => exact decode_F S S' A X
  | G S' A V c => exact decode_G S S' A V c
  | H S' A L R => exact decode_H S S' A L R
  | T S' A X =>
    simp only [Decodable] at h
    subst h
    exact decode_T S' A X
  | I R pk M => exact decode_I S R pk M h
  | D R S' digestI => exact decode_D S R S' digestI
  | paramHash => exact decode_paramHash S
  | seed K mode role hashP => exact decode_seed S K mode role hashP
  | randomizer prf S' M c => exact decode_randomizer S prf S' M c
  | sibling prf S' A => exact decode_sibling S prf S' A

/-- **ENC2, R1**: `Call.point` is injective on the calls that `decode S` reads back. -/
@[roadmap "ENC2"]
theorem point_injOn (S : Node) : Set.InjOn Call.point {c | Decodable S c} := by
  intro c hc c' hc' h
  have h1 := decode_point S c hc
  rw [h, decode_point S c' hc'] at h1
  exact (Option.some.inj h1).symm

/-- **ENC2, R1**: within one key, distinct calls have distinct points. -/
theorem point_injOn_ofSeed (S : Node) : Set.InjOn Call.point {c | OfSeed S c} :=
  fun _ hc _ hc' h => point_injOn S (decodable_of_ofSeed hc) (decodable_of_ofSeed hc') h

/-- Two T calls with one point have one public seed. -/
theorem T_seed_eq {S S' : Node} {A A' : Address} {X X' : Array Node}
    (h : (Call.T S A X).point = (Call.T S' A' X').point) : S = S' := by
  simp only [Call.point, Point.blake2b.injEq] at h
  have h1 := congrArg (fun b : Bytes => b.toList.take 20) h
  simp only [Array.toList_append, List.append_assoc] at h1
  rw [List.take_left' (by simp), List.take_left' (by simp)] at h1
  exact Vector.toArray_inj.mp (Array.toList_inj.mp h1)

/-- The all-zero node. -/
def zeroNode : Node := Vector.replicate 20 0

theorem zeroNode_ne : zeroNode.toArray ≠ messageLabel := by decide

/-- A public seed for which both `c` and `c'` are decodable when they have one point: the seed of
the first T call among them, else the zero node. -/
def commonSeed : Call → Call → Node
  | .T S _ _, _ => S
  | _, .T S _ _ => S
  | _, _ => zeroNode

/-- The calls other than T calls whose public seed is the message label. -/
def NotLabelT (c : Call) : Prop := ∀ S A X, c = .T S A X → S.toArray ≠ messageLabel

theorem decodable_commonSeed_left {c c' : Call} (hc : NotLabelT c) (hc' : NotLabelT c') :
    Decodable (commonSeed c c') c := by
  cases c with
  | T S A X => rfl
  | I R pk M =>
    right
    cases c' with
    | T S' A' X' => exact hc' S' A' X' rfl
    | _ => exact zeroNode_ne
  | _ => trivial

theorem decodable_commonSeed_right {c c' : Call} (hc : NotLabelT c) (hc' : NotLabelT c')
    (h : c.point = c'.point) : Decodable (commonSeed c c') c' := by
  cases c' with
  | T S' A' X' =>
    cases c with
    | T S A X => exact (T_seed_eq h).symm
    | _ => rfl
  | I R pk M =>
    right
    cases c with
    | T S A X => exact hc S A X rfl
    | _ => exact zeroNode_ne
  | _ => trivial

/-- **ENC2, R1**: `Call.point` is injective on all calls other than T calls whose public seed is
the message label. `T_point_eq_I` shows that the exception is necessary. -/
theorem point_inj {c c' : Call} (hc : NotLabelT c) (hc' : NotLabelT c')
    (h : c.point = c'.point) : c = c' :=
  point_injOn (commonSeed c c') (decodable_commonSeed_left hc hc')
    (decodable_commonSeed_right hc hc' h) h

/-- A T call whose public seed is the message label has the point of an I call: randomizer, public
seed and root zero, and a message of 48 zero bytes followed by the address and the nodes of T. -/
theorem T_point_eq_I (S : Node) (A : Address) (X : Array Node) (hS : S.toArray = messageLabel) :
    (Call.T S A X).point
      = (Call.I zeroNode { S := zeroNode, root := zeroNode }
          (zeros 48 ++ A.encode ++ concatNodes X)).point := by
  have hz : zeros 108 = zeros 20 ++ (zeros 20 ++ (zeros 20 ++ zeros 48)) := by
    simp [zeros, Array.replicate_append_replicate]
  simp only [Call.point, PublicKey.encode, hS, hz, Array.append_assoc]
  rfl

/-! ## Roles and tweaks (ENC2, ENC4) -/

/-- The ten roles of the table of spec section 3. -/
inductive Role where
  | F
  | G
  | H
  | T
  | I
  | D
  | paramHash
  | seed
  | randomizer
  | sibling
  deriving DecidableEq, Repr

/-- The role of a call. -/
def role : Call → Role
  | .F .. => .F
  | .G .. => .G
  | .H .. => .H
  | .T .. => .T
  | .I .. => .I
  | .D .. => .D
  | .paramHash => .paramHash
  | .seed .. => .seed
  | .randomizer .. => .randomizer
  | .sibling .. => .sibling

/-- The address of a call, for the five calls that take one. -/
def address : Call → Option Address
  | .F _ A _ => some A
  | .G _ A _ _ => some A
  | .H _ A _ _ => some A
  | .T _ A _ => some A
  | .sibling _ _ A => some A
  | _ => none

/-- The tweak of a call (ENC4): its role and its address, for the five calls that take an
address. -/
def tweak (c : Call) : Option (Role × Address) := (address c).map (role c, ·)

/-- ENC2: decodable calls with one point have one role, one address and one payload. -/
theorem eq_of_point_eq {S : Node} {c c' : Call} (hc : Decodable S c) (hc' : Decodable S c')
    (h : c.point = c'.point) : role c = role c' ∧ address c = address c' ∧ c = c' := by
  obtain rfl := point_injOn S hc hc' h
  exact ⟨rfl, rfl, rfl⟩

/-- ENC2: decodable calls of different roles have different points. -/
theorem point_ne_of_role_ne {S : Node} {c c' : Call} (hc : Decodable S c)
    (hc' : Decodable S c') (h : role c ≠ role c') : c.point ≠ c'.point :=
  fun hp => h (eq_of_point_eq hc hc' hp).1

/-- ENC4: decodable calls with one point have one tweak. -/
@[roadmap "ENC4"]
theorem tweak_eq_of_point_eq {S : Node} {c c' : Call} (hc : Decodable S c)
    (hc' : Decodable S c') (h : c.point = c'.point) : tweak c = tweak c' := by
  obtain rfl := point_injOn S hc hc' h
  rfl

/-! ## The primitive of a digit-hash point (R1) -/

section Returns

variable {α β : Type}

/-- Every value that the reader `p` returns satisfies `Q`. -/
def Returns (Q : α → Prop) (p : Reader α) : Prop := ∀ l a r, p l = some (a, r) → Q a

theorem returns_pure {Q : α → Prop} {a : α} (h : Q a) : Returns Q (pure a : Reader α) := by
  intro l b r hb
  rw [Reader.pure_apply] at hb
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
  exact h

theorem returns_bind {Q : β → Prop} {p : Reader α} {f : α → Reader β}
    (h : ∀ a, Returns Q (f a)) : Returns Q (p >>= f) := by
  intro l b r hb
  cases hp : p l with
  | none =>
    rw [Reader.bind_none hp] at hb
    cases hb
  | some ar =>
    obtain ⟨a, r'⟩ := ar
    rw [Reader.bind_apply hp] at hb
    exact h a _ _ _ hb

theorem Returns.run {Q : α → Prop} {p : Reader α} (h : Returns Q p) {l : List UInt8} {a : α}
    (hr : Reader.run p l = some a) : Q a := by
  unfold Reader.run at hr
  split at hr
  · rename_i a' hp
    obtain rfl := Option.some.inj hr
    exact h _ _ _ hp
  · cases hr

/-- A value of the first of two alternatives, or of the second. -/
theorem orElse_cases {x y : Option α} {a : α} (h : (x <|> y) = some a) :
    x = some a ∨ y = some a := by
  cases x with
  | none => exact .inr (by simpa using h)
  | some b => exact .inl (by simpa using h)

/-- The decoder returns no digit-hash call at a point of BLAKE2b, keyed or not. -/
theorem role_ne_G_of_decode {S₀ : Node} {p : Point} (hp : ∀ i, p ≠ .blake2s i) {c : Call}
    (h : decode S₀ p = some c) : role c ≠ .G := by
  have hD : Returns (fun c => role c ≠ .G) parseD := by
    unfold parseD
    repeat (first | exact returns_pure (by simp [role]) | refine returns_bind fun _ => ?_)
  have hT : Returns (fun c => role c ≠ .G) (parseT S₀) := by
    unfold parseT
    repeat (first | exact returns_pure (by simp [role]) | refine returns_bind fun _ => ?_)
  have hI : Returns (fun c => role c ≠ .G) parseI := by
    unfold parseI
    repeat (first | exact returns_pure (by simp [role]) | refine returns_bind fun _ => ?_)
  cases p with
  | blake2s i => exact absurd rfl (hp i)
  | blake2b i =>
    have h' : decodeBlake2b S₀ i.toList = some c := h
    unfold decodeBlake2b at h'
    split at h'
    · obtain rfl := Option.some.inj h'
      simp [role]
    · split at h'
      · exact hD.run h'
      · rcases orElse_cases h' with h' | h'
        · exact hT.run h'
        · exact hI.run h'
  | blake2bKey40 K i =>
    have h' : Reader.run (parseSeed K) i.toList = some c := h
    refine Returns.run (Q := fun c => role c ≠ .G) ?_ h'
    unfold parseSeed
    repeat (first | exact returns_pure (by simp [role]) | refine returns_bind fun _ => ?_)
  | blake2bKey20 prf i =>
    have h' : (Reader.run (parseSibling prf) i.toList <|>
        Reader.run (parseRandomizer prf) i.toList) = some c := h
    rcases orElse_cases h' with h' | h'
    · refine Returns.run (Q := fun c => role c ≠ .G) ?_ h'
      unfold parseSibling
      repeat (first | exact returns_pure (by simp [role]) | refine returns_bind fun _ => ?_)
    · refine Returns.run (Q := fun c => role c ≠ .G) ?_ h'
      unfold parseRandomizer
      repeat (first | exact returns_pure (by simp [role]) | refine returns_bind fun _ => ?_)

/-- **A point that decodes to a digit-hash call is a point of BLAKE2s** (R1), relative to every
public seed. -/
theorem blake2s_of_decode_G {S₀ : Node} {p : Point} {S : Node} {A : Address} {V : Node}
    {c : UInt32} (h : decode S₀ p = some (.G S A V c)) : ∃ i, p = .blake2s i := by
  by_contra hp
  exact role_ne_G_of_decode (fun i hi => hp ⟨i, hi⟩) h rfl

end Returns

/-! ## The encodings are injective (ENC1) -/

/-- ENC1: `be32` is injective. -/
theorem be32_injective : Function.Injective be32 := by
  intro x y h
  have h1 := word32_apply x []
  rw [h, word32_apply] at h1
  exact (Prod.mk.inj (Option.some.inj h1)).1.symm

/-- ENC1: `be64` is injective. -/
theorem be64_injective : Function.Injective be64 := by
  intro x y h
  have h1 := word64_apply x []
  rw [h, word64_apply] at h1
  exact (Prod.mk.inj (Option.some.inj h1)).1.symm

/-- ENC1: the type number is injective. -/
theorem addrType_byte_injective : Function.Injective AddrType.byte := by
  intro x y h
  have h1 := addrTypeOfByte_byte x
  rw [h, addrTypeOfByte_byte] at h1
  exact (Option.some.inj h1).symm

/-- **ENC1**: the 22-byte address encoding is injective. -/
@[roadmap "ENC1"]
theorem address_encode_injective : Function.Injective Address.encode := by
  intro A B h
  have h1 := Reader.address_apply A []
  rw [h, Reader.address_apply] at h1
  exact (Prod.mk.inj (Option.some.inj h1)).1.symm

/-! ## Block facts (ENC3) -/

/-- The input bytes of a point. -/
def input : Point → Bytes
  | .blake2s input => input
  | .blake2b input => input
  | .blake2bKey40 _ input => input
  | .blake2bKey20 _ input => input

/-- ENC3: an F input is 106 bytes. -/
theorem F_size (S : Node) (A : Address) (X : Node) : (input (Call.F S A X).point).size = 106 := by
  simp [input, Call.point]

/-- ENC3: a G input is 86 bytes. -/
theorem G_size (S : Node) (A : Address) (V : Node) (c : UInt32) :
    (input (Call.G S A V c).point).size = 86 := by
  simp [input, Call.point]

/-- ENC3: an H input is 126 bytes. -/
theorem H_size (S : Node) (A : Address) (L R : Node) :
    (input (Call.H S A L R).point).size = 126 := by
  simp [input, Call.point]

/-- ENC3: a T input of `k` nodes is `150 + 20·k` bytes. -/
theorem T_size (S : Node) (A : Address) (X : Array Node) :
    (input (Call.T S A X).point).size = 150 + 20 * X.size := by
  simp [input, Call.point]
  omega

/-- ENC3: a T input of 18 FORS roots is 510 bytes. -/
theorem T_size_fors (S : Node) (A : Address) (X : Array Node) (hX : X.size = 18) :
    (input (Call.T S A X).point).size = 510 := by
  rw [T_size, hX]

/-- ENC3: a T input of 53 chain ends is 1,210 bytes. -/
theorem T_size_ots (S : Node) (A : Address) (X : Array Node) (hX : X.size = 53) :
    (input (Call.T S A X).point).size = 1210 := by
  rw [T_size, hX]

/-- ENC3: an I input is `80 + |M|` bytes. -/
theorem I_size (R : Node) (pk : PublicKey) (M : Bytes) :
    (input (Call.I R pk M).point).size = 80 + M.size := by
  simp [input, Call.point, PublicKey.encode]
  omega

/-- ENC3: a D input is exactly 128 bytes, one BLAKE2b block. -/
theorem D_size (R S : Node) (digestI : Vector UInt8 64) :
    (input (Call.D R S digestI).point).size = 128 := by
  simp [input, Call.point]

/-- ENC3: the parameter hash input P is 182 bytes. -/
theorem paramHash_size : (input Call.paramHash.point).size = 182 := by
  simp [input, Call.point]

/-- ENC3: a seed derivation input is 85 bytes. -/
theorem seed_size (K : Vector UInt8 40) (mode : Mode) (role : SeedRole)
    (hashP : Vector UInt8 64) : (input (Call.seed K mode role hashP).point).size = 85 := by
  simp [input, Call.point]

/-- ENC3: a randomizer input is `44 + |M|` bytes. -/
theorem randomizer_size (prf S : Node) (M : Bytes) (c : UInt32) :
    (input (Call.randomizer prf S M c).point).size = 44 + M.size := by
  simp [input, Call.point]
  omega

/-- ENC3: a derived sibling input is 69 bytes. -/
theorem sibling_size (prf S : Node) (A : Address) :
    (input (Call.sibling prf S A).point).size = 69 := by
  simp [input, Call.point]

/-- The padded public seed `S || 44 zero bytes` is one 64-byte BLAKE2s block. -/
theorem paddedSeed_size (S : Node) : (S.toArray ++ zeros 44).size = 64 := by
  simp

/-- ENC3: an F input is the padded public seed, one full BLAKE2s block, followed by the 42 bytes
of the address and the node. -/
theorem F_firstBlock (S : Node) (A : Address) (X : Node) :
    input (Call.F S A X).point = (S.toArray ++ zeros 44) ++ (A.encode ++ X.toArray) ∧
      (A.encode ++ X.toArray).size = 42 := by
  simp [input, Call.point, Array.append_assoc]

/-- ENC3: an H input is the padded public seed, one full BLAKE2s block, followed by the 62 bytes
of the address and the two nodes. -/
theorem H_firstBlock (S : Node) (A : Address) (L R : Node) :
    input (Call.H S A L R).point = (S.toArray ++ zeros 44) ++ (A.encode ++ L.toArray ++ R.toArray) ∧
      (A.encode ++ L.toArray ++ R.toArray).size = 62 := by
  simp [input, Call.point, Array.append_assoc]

/-- ENC3: a T input begins with `S || 108 zero bytes`, one full 128-byte BLAKE2b block, followed
by the address and the nodes. -/
theorem T_firstBlock (S : Node) (A : Address) (X : Array Node) :
    input (Call.T S A X).point = (S.toArray ++ zeros 108) ++ (A.encode ++ concatNodes X) ∧
      (S.toArray ++ zeros 108).size = 128 := by
  simp [input, Call.point, Array.append_assoc]

end Bonsai.Enc
