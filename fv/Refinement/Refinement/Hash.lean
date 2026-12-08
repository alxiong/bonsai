import Refinement.Convert

/-!
# Refinement of `src/hash.rs`

One lemma per extracted function of `src/hash.rs`: the reader, `truncate`, `bits`, positions and
addresses, the hash roles F, H and T, `fold_path` and the message digest.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open Surface.Spec
open zpq_blake2_160

/-! ## Reader and truncation -/

/-- `Reader::take` returns the first `len` bytes and leaves the rest. -/
@[step]
theorem Reader.take_spec (self : hash.Reader) (len : Usize) (h : len.val ≤ self.length) :
    hash.Reader.take self len
      ⦃ head rest => head.val = self.val.take len.val ∧ rest.val = self.val.drop len.val ⦄ := by
  unfold hash.Reader.take
  step*

/-- `truncate` returns the first 20 bytes of a slice of at least 20 bytes. -/
@[step]
theorem truncate_spec (digest : Slice U8) (h : 20 ≤ digest.length) :
    hash.truncate digest ⦃ r => r.val = digest.val.take 20 ⦄ := by
  unfold hash.truncate
  step*
  · simp [global_simps]; scalar_tac
  · simp_all [global_simps]
  · simp_all [global_simps]

/-- `Reader::node` returns the first 20 bytes and leaves the rest. -/
@[step]
theorem Reader.node_spec (self : hash.Reader) (h : 20 ≤ self.length) :
    hash.Reader.node self
      ⦃ a rest => a.val = self.val.take 20 ∧ rest.val = self.val.drop 20 ⦄ := by
  unfold hash.Reader.node
  step*
  · simp [global_simps]; scalar_tac
  · simp_all [global_simps]
  · simp_all [global_simps]

/-! ## Bits -/

/-- `u32::from` of a byte keeps its value. -/
@[step]
theorem FromU32U8_spec (x : U8) :
    lift (core.convert.num.FromU32U8.from x) ⦃ r => r.val = x.val ⦄ := by
  simp [lift]

/-- The loop of `hash::bits`, from a state that holds the bits read so far. -/
theorem bits_loop_spec (data : Slice U8) (start count : Usize) (value : U32) (bit : Usize)
    (h : start.val + count.val ≤ 8 * data.length) (hc : count.val ≤ 32)
    (hmax : start.val + count.val ≤ Usize.max)
    (hb : start.val ≤ bit.val) (hb' : bit.val ≤ start.val + count.val)
    (hv : value.val = bits (ofSlice data) start.val (bit.val - start.val)) :
    hash.bits_loop data start count value bit
      ⦃ r => r.val = bits (ofSlice data) start.val count.val ⦄ := by
  unfold hash.bits_loop
  apply loop.spec_decr_nat
    (measure := fun (p : U32 × Usize) => start.val + count.val - p.2.val)
    (inv := fun (p : U32 × Usize) => start.val ≤ p.2.val ∧ p.2.val ≤ start.val + count.val ∧
      p.1.val = bits (ofSlice data) start.val (p.2.val - start.val))
  · rintro ⟨value, bit⟩ ⟨hb, hb', hv⟩
    simp only at hb hb' hv ⊢
    unfold hash.bits_loop.body
    have hlt := bits_lt (ofSlice data) start.val (bit.val - start.val)
    step*
    have hv' : value.val < 2 ^ 31 := by
      have : 2 ^ (bit.val - start.val) ≤ 2 ^ 31 :=
        Nat.pow_le_pow_right (by decide) (by scalar_tac)
      omega
    have hsub : bit1.val - start.val = bit.val - start.val + 1 := by scalar_tac
    refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
    rw [hsub, bits_succ, ← hv, bit_ofSlice _ _ (by scalar_tac), value1_post, UScalar.val_or,
      i1_post, i8_post, i7_post, UScalar.val_and, i6_post, i5_post, i4_post, i3_post]
    have := bits_step value.val (data.val[bit.val / 8]'(by scalar_tac)).val (7 - bit.val % 8) hv'
    simp_all
  · exact ⟨hb, hb', hv⟩

/-- `hash::bits` equals `Surface.Spec.bits` when the bits lie inside `data` and fit a `u32`. -/
@[step]
theorem bits_spec (data : Slice U8) (start count : Usize)
    (h : start.val + count.val ≤ 8 * data.length) (hc : count.val ≤ 32)
    (hmax : start.val + count.val ≤ Usize.max) :
    hash.bits data start count ⦃ r => r.val = bits (ofSlice data) start.val count.val ⦄ :=
  bits_loop_spec data start count 0#u32 start h hc hmax (Nat.le_refl _) (by omega) (by simp)

/-! ## Positions and addresses -/

/-- `HEIGHTS[layer]` is the height of the layer. -/
@[step]
theorem heights_index_spec (layer : Usize) (h : layer.val < 3) :
    Array.index_usize params.HEIGHTS layer ⦃ r => r.val = height ⟨layer.val, h⟩ ⦄ := by
  simp only [global_simps]
  rcases usize_cases3 layer h with rfl | rfl | rfl <;> step* <;> simp_all

/-- `Position::new` equals `position`. -/
@[step]
theorem Position.new_spec (layer : Usize) (index : U32) (h : layer.val < 3) :
    hash.Position.new layer index ⦃ r => PosRel r (position ⟨layer.val, h⟩ (u32 index)) ⦄ := by
  unfold hash.Position.new
  step
  have hh : height.val = 8 ∨ height.val = 16 := by
    rcases usize_cases3 layer h with rfl | rfl | rfl <;> simp_all
  rcases hh with hh | hh <;>
  · step*
    constructor
    · rfl
    · apply UInt32.toBitVec_inj.mp
      simp [position, i_post1, hh, ← height_post]
    · apply UInt32.toNat_inj.mp
      simp [position, i3_post, i2_post, i1_post, hh, ← height_post, UScalar.val_and]
      first
        | exact and_mask _ 8 _ _ (by scalar_tac) (by decide)
        | exact and_mask _ 16 _ _ (by scalar_tac) (by decide)

/-- `u64::from` of a `u32` zero-extends it. -/
@[step]
theorem FromU64U32_spec (x : U32) :
    lift (core.convert.num.FromU64U32.from x) ⦃ r => r.bv = x.bv.setWidth 64 ⦄ := by
  simp [lift]

/-- `Position::address` returns the 22 bytes of `Address.encode`. -/
@[step]
theorem Position.address_spec (k : hash.Position) (p : Position) (hk : PosRel k p)
    (kind : hash.Kind) (w0 w1 w2 : U32) :
    hash.Position.address k kind (Array.make 3#usize [w0, w1, w2])
      ⦃ r => ofArray r = (p.address (addrType kind) (u32 w0) (u32 w1) (u32 w2)).encode ⦄ := by
  unfold hash.Position.address
  step*
  have hval : (index_mut_back3 s11).val =
      [i] ++ a.val ++ [i2] ++ a1.val ++ a2.val ++ a3.val := by
    simp [s9_post2, s6_post2, s3_post2, s_post2, out3_post, out1_post, s11_post, s10_post,
      s8_post, s7_post, s5_post, s4_post, s2_post, s1_post, a_post, a1_post, a2_post, a3_post,
      toBEBytes32, toBEBytes64, List.setSlice!]
  have h1 : ofList [i] = #[p.layer.val.toUInt8] := by
    simp [ofList, i_post, layer_byte, hk.layer]
  have h2 : ofList [i2] = #[(addrType kind).byte] := by simp [ofList, i2_post, kind_byte]
  have h3 : UInt64.ofBitVec i1.bv = p.tree.toUInt64 := by rw [i1_post, ← hk.tree]; rfl
  have h4 : i3 = w0 := by simp [i3_post]
  have h5 : i4 = w1 := by simp [i4_post]
  have h6 : i5 = w2 := by simp [i5_post]
  simp only [ofArray, hval, ofList_append, a_post, a1_post, a2_post, a3_post, be32_bytes,
    be64_bytes, Address.encode, Position.address, h1, h2, h3, h4, h5, h6]

/-- `Position::tree_node` is the address `Position.treeNode`. -/
@[step]
theorem Position.tree_node_spec (k : hash.Position) (p : Position) (hk : PosRel k p)
    (height index : U32) :
    hash.Position.tree_node k height index
      ⦃ r => ofArray r = (p.treeNode height.val index.val).encode ⦄ := by
  unfold hash.Position.tree_node
  step*
  simp_all [Position.treeNode, toUInt32_val]
  rfl

/-- `Position::fors_node` is the address `Position.forsNode`. -/
@[step]
theorem Position.fors_node_spec (k : hash.Position) (p : Position) (hk : PosRel k p)
    (height index : U32) :
    hash.Position.fors_node k height index
      ⦃ r => ofArray r = (p.forsNode height.val index.val).encode ⦄ := by
  unfold hash.Position.fors_node
  step*
  simp_all [Position.forsNode, toUInt32_val, hk.leaf]
  rfl

/-! ## Hash roles -/

/-- `truncate` of a digest of at least 20 bytes is the node of its first 20 bytes. -/
theorem truncate_digest_spec {n : Usize} {m : Nat} (d : Vector UInt8 m) (h : m = n.val)
    (hm : 20 ≤ m) :
    hash.truncate (Std.Array.to_slice (toArray d h))
      ⦃ r => node r = Vector.ofFn fun i : Fin 20 => d[i.val] ⦄ := by
  apply WP.spec_mono (truncate_spec _ (by simp; omega))
  intro r hr
  ext i hi
  simp [node, ofArray, ofList, hr]

/-- The seed block of the boundary is the seed followed by zero bytes. -/
theorem block_eq (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S) (len : Nat) :
    primitive.Seeded.block hashes.seeded len = S.toArray ++ zeros (len - 20) := by
  rw [← hS.seeded]; rfl

/-- `Hashes::f` equals F. -/
@[step]
theorem Hashes.f_spec (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (address : Std.Array U8 22#usize) (A : Address) (hA : ofArray address = A.encode)
    (value : Std.Array U8 20#usize) :
    hash.Hashes.f hashes address value
      ⦃ r => node r = Id.run (Hashes.blake2.F S A (node value)) ⦄ := by
  unfold hash.Hashes.f primitive.Seeded.short
  simp only [lift, bind_ok]
  apply WP.spec_mono (truncate_digest_spec (m := 32) _ _ (by decide))
  intro r hr
  rw [hr]
  simp [Hashes.F, Hashes.query, Call.point, Hashes.blake2, block_eq hashes S hS, hA,
    ofArrays_singleton]

/-- `Hashes::h` equals H. -/
@[step]
theorem Hashes.h_spec (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (address : Std.Array U8 22#usize) (A : Address) (hA : ofArray address = A.encode)
    (left right : Std.Array U8 20#usize) :
    hash.Hashes.h hashes address left right
      ⦃ r => node r = Id.run (Hashes.blake2.H S A (node left) (node right)) ⦄ := by
  unfold hash.Hashes.h primitive.Seeded.short
  simp only [lift, bind_ok]
  apply WP.spec_mono (truncate_digest_spec (m := 32) _ _ (by decide))
  intro r hr
  rw [hr]
  simp [Hashes.H, Hashes.query, Call.point, Hashes.blake2, block_eq hashes S hS, hA,
    ofArrays_pair]

/-- `Hashes::t` equals T. -/
@[step]
theorem Hashes.t_spec (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (address : Std.Array U8 22#usize) (A : Address) (hA : ofArray address = A.encode)
    (ns : Slice (Std.Array U8 20#usize)) :
    hash.Hashes.t hashes address ns
      ⦃ r => node r = Id.run (Hashes.blake2.T S A (nodes ns.val)) ⦄ := by
  unfold hash.Hashes.t primitive.Seeded.long
  simp only [lift, bind_ok]
  apply WP.spec_mono (truncate_digest_spec (m := 64) _ _ (by decide))
  intro r hr
  rw [hr]
  simp [Hashes.T, Hashes.query, Call.point, Hashes.blake2, block_eq hashes S hS, hA,
    ofArrays_eq_concatNodes, first20]

/-! ## Merkle paths -/

/-- The loop of `fold_path`, from a state with `n` siblings left in `path`: it equals `foldPath`
with the parent hash H at the addresses `addr`, which the closure `address_at` computes. -/
theorem fold_path_loop_spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (U32 × U32) (Std.Array U8 22#usize))
    (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (address_at : T0) (addr : Nat → Nat → Address)
    (haddr : ∀ h i : U32,
      inst.call address_at (h, i) ⦃ a => ofArray a = (addr h.val i.val).encode ⦄)
    (nd : Std.Array U8 20#usize) (index : U32) (path : Slice U8) (height : U32)
    (offset : Usize) (n : Nat) (hlen : path.length = offset.val + 20 * n)
    (hmax : path.length + 20 ≤ Usize.max)
    (hh : height.val + n ≤ U32.max) (hpos : 1 ≤ height.val) :
    hash.fold_path_loop inst hashes nd index path address_at height offset ⦃ r =>
      node r = Id.run (foldPath (fun h i L R => Hashes.blake2.H S (addr h i) L R)
        (height.val - 1) index.val (node nd)
        (List.ofFn fun j : Fin n => nodeAt (ofSlice path) (offset.val + 20 * j))) ⦄ := by
  unfold hash.fold_path_loop
  apply loop.spec_decr_nat
    (measure := fun (p : Std.Array U8 20#usize × U32 × U32 × Usize) => path.length - p.2.2.2.val)
    (inv := fun (p : Std.Array U8 20#usize × U32 × U32 × Usize) =>
      ∃ n', path.length = p.2.2.2.val + 20 * n' ∧ p.2.2.1.val + n' ≤ U32.max ∧ 1 ≤ p.2.2.1.val ∧
        Id.run (foldPath (fun h i L R => Hashes.blake2.H S (addr h i) L R)
          (p.2.2.1.val - 1) p.2.1.val (node p.1)
          (List.ofFn fun j : Fin n' => nodeAt (ofSlice path) (p.2.2.2.val + 20 * j))) =
        Id.run (foldPath (fun h i L R => Hashes.blake2.H S (addr h i) L R)
          (height.val - 1) index.val (node nd)
          (List.ofFn fun j : Fin n => nodeAt (ofSlice path) (offset.val + 20 * j))))
  · rintro ⟨nd', index', height', offset'⟩ ⟨n', hlen', hh', hpos', heq⟩
    simp only at hlen' hh' hpos' heq ⊢
    unfold hash.fold_path_loop.body
    simp only [global_simps]
    step*
    · have hsib : node sibling = nodeAt (ofSlice path) offset'.val := by
        apply node_eq_nodeAt
        simp [sibling_post, s_post, List.slice, i_post]
      have hpar : (i2 = 0#u32) ↔ index'.val % 2 = 0 := by
        rw [UScalar.eq_equiv, i2_post, UScalar.val_and]
        simp
      obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by scalar_tac⟩
      have e0 : height'.val - 1 + 1 = height'.val := by omega
      rw [List.ofFn_succ, foldPath_cons, e0] at heq
      have hpar' := hpar
      by_cases hi2 : i2 = 0#u32 <;> simp only [hi2, ↓reduceIte, bind_ok] <;>
        simp only [hi2, false_iff, true_iff] at hpar' <;>
      · step*
        have e1 : height1.val - 1 = height'.val := by scalar_tac
        have e2 : index1.val = index'.val / 2 := by
          simp [index1_post, Nat.shiftRight_eq_div_pow]
        have e3 : ∀ j : Fin m, i.val + 20 * j.val = offset'.val + 20 * (j.succ).val := by
          intro j; simp; scalar_tac
        refine ⟨⟨m, by scalar_tac, by scalar_tac, by scalar_tac, ?_⟩, by scalar_tac⟩
        simp [← heq, e1, e2, e3, node1_post, hpar', a1_post, a2_post, hsib]
    · obtain rfl : n' = 0 := by scalar_tac
      simpa [foldPath_nil] using heq
  · exact ⟨n, hlen, hh, hpos, rfl⟩

/-- `fold_path` equals `foldPath` from height 0 on the `n` nodes of `path`. -/
theorem fold_path_spec {T0 : Type}
    (inst : core.ops.function.Fn T0 (U32 × U32) (Std.Array U8 22#usize))
    (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (address_at : T0) (addr : Nat → Nat → Address)
    (haddr : ∀ h i : U32,
      inst.call address_at (h, i) ⦃ a => ofArray a = (addr h.val i.val).encode ⦄)
    (nd : Std.Array U8 20#usize) (index : U32) (path : Slice U8) (n : Nat)
    (hlen : path.length = 20 * n) (hn : n ≤ 1000) :
    hash.fold_path inst hashes nd index path address_at ⦃ r =>
      node r = Id.run (foldPath (fun h i L R => Hashes.blake2.H S (addr h i) L R)
        0 index.val (node nd) (List.ofFn fun j : Fin n => nodeAt (ofSlice path) (20 * j))) ⦄ := by
  have h := fold_path_loop_spec inst hashes S hS address_at addr haddr nd index path 1#u32
    0#usize n (by simpa using hlen) (by scalar_tac) (by scalar_tac) (by simp)
  simpa using h

/-! ## Message digest -/

/-- The Rust message label is the specification's message label. -/
theorem message_label : ofSlice params.MESSAGE_LABEL = messageLabel := by
  simp only [global_simps]
  rfl

/-- The Rust digest label is the specification's digest label. -/
theorem digest_label : ofSlice params.DIGEST_LABEL = digestLabel := by
  simp only [global_simps]
  rfl

/-- `hash::inner_hash` equals the first digest stage I. -/
@[step]
theorem inner_hash_spec (randomizer : Std.Array U8 20#usize)
    (public_key : Std.Array U8 40#usize) (message : Slice U8) :
    hash.inner_hash randomizer public_key message ⦃ r =>
      ofArray r = (Id.run (Hashes.blake2.I (node randomizer) (pkOf public_key)
        (ofSlice message))).toArray ⦄ := by
  unfold hash.inner_hash primitive.blake2b_512
  simp [lift, Hashes.I, Hashes.query, Call.point, Hashes.blake2, ofSlices_cons, ofSlices_nil,
    pkOf_encode, message_label]

/-- `hash::message_hash` equals the message digest D. -/
@[step]
theorem message_hash_spec (randomizer : Std.Array U8 20#usize)
    (public_key : Std.Array U8 40#usize) (message : Slice U8) :
    hash.message_hash randomizer public_key message ⦃ r =>
      ofArray r = (Id.run (messageDigest Hashes.blake2 (node randomizer) (pkOf public_key)
        (ofSlice message))).toArray ⦄ := by
  unfold hash.message_hash primitive.blake2b_512
  step*
  · simp [global_simps]
  · have h1 : ofSlice s1 = (pkOf public_key).S.toArray := by
      rw [pkOf_S]; simp [ofSlice, s1_post, List.slice, global_simps]
    have h3 : ofSlice s3 = zeros 4 := by rw [s3_post]; rfl
    simp [messageDigest, Hashes.D, Hashes.query, Call.point, Hashes.blake2, s4_post,
      ofSlices_cons, ofSlices_nil, digest_label, s_post, s2_post, inner_post, h1, h3]

/-- The closure of `message_digest` reads the ten bits of one FORS index. -/
theorem message_digest_closure_spec (c : Std.Array U8 64#usize) (i : Usize) (hi : i.val < 18) :
    hash.message_digest.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut c i
      ⦃ v g => v.val = bits (ofArray c) (10 * i.val) 10 ∧ g = c ⦄ := by
  unfold hash.message_digest.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
  simp only [global_simps]
  step*
  simp_all [Nat.mul_comm]

/-- `hash::message_digest` returns the eighteen FORS indices of D, zero grinding bits and the
position J of D. -/
@[step]
theorem message_digest_spec (randomizer : Std.Array U8 20#usize)
    (public_key : Std.Array U8 40#usize) (message : Slice U8) :
    hash.message_digest randomizer public_key message ⦃ r =>
      (∀ t < 18, r.fors_leaves.val[t]!.val =
        bits (Id.run (messageDigest Hashes.blake2 (node randomizer) (pkOf public_key)
          (ofSlice message))).toArray (10 * t) 10) ∧
      r.grind = 0#u32 ∧
      u32 r.index = positionJ (Id.run (messageDigest Hashes.blake2 (node randomizer)
        (pkOf public_key) (ofSlice message))) ⦄ := by
  unfold hash.message_digest
  simp only [global_simps]
  step
  step
  step with core.array.from_fn.spec_stateless_getElem!
    (post := fun j (v : U32) => v.val = bits (ofArray digest) (10 * j) 10)
  · intro i hi
    exact message_digest_closure_spec digest i hi
  · step*
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      simp_all
    · have : i1.val = 0 := by simpa using i1_post
      scalar_tac
    · rw [← toUInt32_val, i2_post, s1_post, ofSlice_to_slice, digest_post, fors_bits_post]
      rfl

end Refinement
