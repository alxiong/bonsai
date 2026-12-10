import Refinement.Fors
import Refinement.Statement

/-!
# Refinement of the verifier

Plan: `fv/plans/rust-refinement.md`, milestone V.

`zpq_blake2_160.verify.verify` is the Lean model of the Rust verifier `src/verify.rs`, generated
by Aeneas (`Extracted/Funs.lean`). The theorem `verify_refines` proves the statement
`VerifyRefines` of `Refinement/Statement.lean`: for every public key `pk`, message `m` and
signature `sig`,

```lean
zpq_blake2_160.verify.verify pk m sig =
  .ok (Surface.Spec.Concrete.verify (ofSlice pk) (ofSlice m) (ofSlice sig))
```

The equation says that the Rust verifier returns the specification's verdict on every input, and
that it never panics, overflows or diverges.

This file has the lemmas for `src/verify.rs`: one layer of the hypertree loop, the loop, the
`debug_assert!` after it, `verify_sized` and `verify`. The lemmas for the functions they call are
in `Hash.lean`, `Wots.lean` and `Fors.lean`. The BLAKE2 calls are the definitions of
`Extracted/FunsExternal.lean`, which are the `Surface.Blake2` functions.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open Surface.Spec
open zpq_blake2_160

/-! ## The specification's side

Lemmas about `Surface.Spec` only: reads at an offset, the layout of a layer, the three layers of
`verifySignature` as the recursive function `layersFrom`, and the length checks of `verify`. -/

/-- A bit of a suffix is the bit of the whole list at the shifted position. -/
theorem bit_drop (l : List U8) (k i : Nat) :
    bit (ofList (l.drop k)) i = bit (ofList l) (8 * k + i) := by
  simp only [bit, getD_ofList_drop]
  rw [show (8 * k + i) / 8 = k + i / 8 by omega, show (8 * k + i) % 8 = i % 8 by omega]

/-- Bits of a suffix are the bits of the whole list at the shifted position. -/
theorem bits_drop (l : List U8) (k start count : Nat) :
    bits (ofList (l.drop k)) start count = bits (ofList l) (8 * k + start) count := by
  induction count with
  | zero => simp
  | succ n ih => rw [bits_succ, bits_succ, ih, bit_drop, Nat.add_assoc]

/-- A word read in a suffix is the word of the whole list at the shifted offset. -/
theorem be32At_drop (l : List U8) (k j : Nat) :
    be32At (ofList (l.drop k)) j = be32At (ofList l) (k + j) := by
  simp only [be32At, bits_drop, Nat.mul_add]

/-- A FORS proof read in a suffix is the proof of the whole list at the shifted offset. -/
theorem ForsProof_read_drop (l : List U8) (k off : Nat) :
    ForsProof.read (ofList (l.drop k)) off = ForsProof.read (ofList l) (k + off) := by
  simp only [ForsProof.read, nodeAt_drop, Nat.add_assoc]

/-- `xmssRootFromSig` with BLAKE2: the one-time public key, then the path fold. -/
theorem xmssRootFromSig_eq (S : Node) (p : Position) (V : Node)
    (layer : XmssSig (height p.layer)) :
    Id.run (xmssRootFromSig Hashes.blake2 S p V layer) =
      match Id.run (otsPublicKeyFromSig Hashes.blake2 S p V layer.counter layer.chains) with
      | none => none
      | some leaf => some (Id.run (rootFromPath (treeParent Hashes.blake2 S p) 0 p.leaf.toNat leaf
          layer.path.toList)) := by
  simp only [xmssRootFromSig, Id.run_bind]
  generalize Id.run (otsPublicKeyFromSig Hashes.blake2 S p V layer.counter layer.chains) = o
  cases o <;> rfl

/-- A public key is 40 bytes. -/
theorem publicKeyBytes_val : publicKeyBytes = 40 := rfl

/-- A signature is 7,812 bytes. -/
theorem signatureBytes_val : signatureBytes = 7812 := rfl

/-- A FORS proof is 220 bytes. -/
theorem forsProofBytes_val : forsProofBytes = 220 := rfl

/-- The FORS proofs start at byte 20 of a signature. -/
theorem offsetFors_val : offsetFors = 20 := rfl

/-- The layout of one layer: the path follows the 1,064 bytes of the one-time signature, and the
layer ends inside the signature. -/
theorem layer_offsets (l : Fin 3) :
    offsetPath l = offsetOts l + 1064 ∧ offsetPath l + 20 * height l ≤ 7812 ∧ height l ≤ 16 := by
  fin_cases l <;> decide

/-- The offset in a signature of the fields of layer `l`, and the signature size for `l = 3`. -/
def layerOffset : Nat → Nat
  | 0 => 3980
  | 1 => 5204
  | 2 => 6428
  | _ => 7812

/-- `layerOffset` at a layer is the offset of its one-time signature, and at the next layer the
end of its path. -/
theorem layerOffset_eq (l : Fin 3) :
    layerOffset l.val = offsetOts l ∧ layerOffset (l.val + 1) = offsetPath l + 20 * height l := by
  fin_cases l <;> decide

/-- The last `k` layers of `verifySignature`: from the node `V` signed at layer `3 - k` and the
index `J` in that layer, whether the root of layer 2 is `root`. -/
def layersFrom (S root : Node) (data : Bytes) : (k : Nat) → UInt32 → Node → Bool
  | 0, _, V => V == root
  | k + 1, J, V =>
    let l : Fin 3 := ⟨2 - k, by omega⟩
    match Id.run (xmssRootFromSig Hashes.blake2 S (position l J) V (XmssSig.read data l)) with
    | none => false
    | some V' => layersFrom S root data k (position l J).tree V'

/-- The first of the remaining layers of `layersFrom`, for layer `l`. -/
theorem layersFrom_succ (S root : Node) (data : Bytes) (l : Fin 3) (J : UInt32) (V : Node) :
    layersFrom S root data (3 - l.val) J V =
      match Id.run (xmssRootFromSig Hashes.blake2 S (position l J) V (XmssSig.read data l)) with
      | none => false
      | some V' => layersFrom S root data (3 - (l.val + 1)) (position l J).tree V' := by
  fin_cases l <;> rfl

/-- `layersFrom` for three layers starts with layer 0. -/
theorem layersFrom_three (S root : Node) (data : Bytes) (J : UInt32) (V : Node) :
    layersFrom S root data 3 J V =
      match Id.run (xmssRootFromSig Hashes.blake2 S (position 0 J) V (XmssSig.read data 0)) with
      | none => false
      | some V' => layersFrom S root data 2 (position 0 J).tree V' := rfl

/-- `layersFrom` for two layers starts with layer 1. -/
theorem layersFrom_two (S root : Node) (data : Bytes) (J : UInt32) (V : Node) :
    layersFrom S root data 2 J V =
      match Id.run (xmssRootFromSig Hashes.blake2 S (position 1 J) V (XmssSig.read data 1)) with
      | none => false
      | some V' => layersFrom S root data 1 (position 1 J).tree V' := rfl

/-- `layersFrom` for one layer is layer 2 and the comparison with the root. -/
theorem layersFrom_one (S root : Node) (data : Bytes) (J : UInt32) (V : Node) :
    layersFrom S root data 1 J V =
      match Id.run (xmssRootFromSig Hashes.blake2 S (position 2 J) V (XmssSig.read data 2)) with
      | none => false
      | some V' => V' == root := rfl

/-- `verifySignature` on a decoded signature, with its three layers as `layersFrom`. -/
theorem verifySignature_eq (pk : PublicKey) (M data : Bytes) (sig : Signature)
    (h : Signature.decode data = some sig) :
    Id.run (verifySignature Hashes.blake2 pk M sig) =
      layersFrom pk.S pk.root data 3
        (positionJ (Id.run (messageDigest Hashes.blake2 (nodeAt data 0) pk M)))
        (Id.run (forsPublicKeyFromSig Hashes.blake2 pk.S
          (position 0 (positionJ (Id.run (messageDigest Hashes.blake2 (nodeAt data 0) pk M))))
          (forsIndices (Id.run (messageDigest Hashes.blake2 (nodeAt data 0) pk M)))
          (Vector.ofFn fun t : Fin 18 => ForsProof.read data (20 + 220 * t)))) := by
  unfold Signature.decode at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp only [verifySignature, Id.run_bind, layersFrom_three, layersFrom_two, layersFrom_one,
      offsetR, offsetFors_val, forsProofBytes_val]
    split
    · rename_i V1 h1
      simp only [h1, Id.run_bind]
      split
      · rename_i V2 h2
        simp only [h2, Id.run_bind]
        split
        · rename_i V3 h3
          simp only [h3]
          rfl
        · rename_i h3
          split
          · rfl
          · rename_i V' hV
            exact absurd hV (h3 V')
      · rename_i h2
        split
        · rfl
        · rename_i V' hV
          exact absurd hV (h2 V')
    · rename_i h1
      split
      · rfl
      · rename_i V' hV
        exact absurd hV (h1 V')
  · simp at h

/-- A Rust public key decodes to `pkOf`. -/
theorem decode_pk (a : Std.Array U8 40#usize) :
    PublicKey.decode (ofArray a) = some (pkOf a) := by
  simp [PublicKey.decode, publicKeyBytes_val, pkOf, nodeBytes]

/-- A slice of other than 40 bytes does not decode to a public key. -/
theorem decode_pk_none (pk : Slice U8) (h : pk.length ≠ 40) :
    PublicKey.decode (ofSlice pk) = none := by
  simp [PublicKey.decode, publicKeyBytes_val, h]

/-- A slice of other than 7,812 bytes does not decode to a signature. -/
theorem decode_sig_none (sig : Slice U8) (h : sig.length ≠ 7812) :
    Signature.decode (ofSlice sig) = none := by
  simp [Signature.decode, signatureBytes_val, h]

/-- The specification's `verify` on inputs that decode is `verifySignature` on the decoded
values. -/
theorem concrete_verify_eq (pk M data : Bytes) (pkv : PublicKey) (sg : Signature)
    (hpk : PublicKey.decode pk = some pkv) (hsg : Signature.decode data = some sg) :
    Surface.Spec.Concrete.verify pk M data =
      Id.run (verifySignature Hashes.blake2 pkv M sg) := by
  simp only [Surface.Spec.Concrete.verify, Surface.Spec.verify, hpk, hsg, Id.run]

/-- The specification's `verify` rejects a public key or a signature of the wrong length. -/
theorem verify_false (pk m sig : Slice U8) (h : pk.length ≠ 40 ∨ sig.length ≠ 7812) :
    Surface.Spec.Concrete.verify (ofSlice pk) (ofSlice m) (ofSlice sig) = false := by
  unfold Surface.Spec.Concrete.verify Surface.Spec.verify
  rcases h with h | h
  · rw [decode_pk_none pk h]; rfl
  · rw [decode_sig_none sig h]
    cases PublicKey.decode (ofSlice pk) <;> rfl

/-! ## One layer -/

/-- The closure that `verify_sized` passes to `fold_path` computes the addresses of tree
nodes. -/
theorem tree_closure_spec (key : hash.Position) (p : Position) (hk : PosRel key p)
    (h i : U32) :
    verify.verify_sized.closure.Insts.CoreOpsFunctionFnPairU32U32ArrayU822.call key
      (h, i) ⦃ a => ofArray a = (p.treeNode h.val i.val).encode ⦄ := by
  unfold verify.verify_sized.closure.Insts.CoreOpsFunctionFnPairU32U32ArrayU822.call
  step*

/-- One iteration of the layer loop of `verify_sized` at layer `l`, with the reader at the fields
of layer `l`: it equals `xmssRootFromSig` on these fields. On acceptance the next state holds
the root, the tree number and the reader after the path. -/
theorem layer_body_spec (root : Std.Array U8 20#usize) (hashes : hash.Hashes) (S : Node)
    (hS : HashesRel hashes S) (sig : Slice U8) (hlen : sig.length = 7812) (l : Fin 3)
    (iter : core.ops.range.Range Usize) (hstart : iter.start.val = l.val)
    (hend : iter.end = 3#usize) (signature : hash.Reader)
    (hsig : signature.val = sig.val.drop (offsetOts l))
    (signed : Std.Array U8 20#usize) (index : U32) :
    verify.verify_sized_loop.body root hashes iter signature signed index ⦃ r =>
      match Id.run (xmssRootFromSig Hashes.blake2 S (position l (u32 index)) (node signed)
        (XmssSig.read (ofSlice sig) l)) with
      | none => r = done false
      | some V => ∃ iter1 signature2 signed1 index1,
          r = cont (iter1, signature2, signed1, index1) ∧
          iter1.start.val = l.val + 1 ∧ iter1.end = 3#usize ∧
          signature2.val = sig.val.drop (offsetPath l + 20 * height l) ∧ node signed1 = V ∧
          u32 index1 = (position l (u32 index)).tree ⦄ := by
  obtain ⟨hoff1, hoff2, hh⟩ := layer_offsets l
  obtain ⟨lv, hl⟩ := l
  simp only at hstart
  subst hstart
  unfold verify.verify_sized_loop.body
  step
  have hlt : iter.start.val < iter.end.val := by scalar_tac
  simp only [hlt, ↓reduceIte] at o_post
  obtain ⟨rfl, hst⟩ := o_post
  have hslen : signature.length = 7812 - offsetOts ⟨iter.start.val, hl⟩ := by
    simp [Slice.length, hsig]; scalar_tac
  simp only
  step
  step
  step
  · rw [hslen]; omega
  · have hx := xmssRootFromSig_eq S (position ⟨iter.start.val, hl⟩ (u32 index)) (node signed)
      (XmssSig.read (ofSlice sig) ⟨iter.start.val, hl⟩)
    rw [hx]
    have hc : be32At (ofSlice signature) 0 =
        (XmssSig.read (ofSlice sig) ⟨iter.start.val, hl⟩).counter := by
      rw [show ofSlice signature = ofList signature.val from rfl, hsig, be32At_drop]
      rfl
    have hv : (Vector.ofFn fun i : Fin 53 => nodeAt (ofSlice signature) (4 + 20 * i)) =
        (XmssSig.read (ofSlice sig) ⟨iter.start.val, hl⟩).chains := by
      rw [show ofSlice signature = ofList signature.val from rfl, hsig]
      simp only [nodeAt_drop, XmssSig.read, Nat.add_assoc]
      rfl
    rw [hc, hv] at o1_post
    cases o1 with
    | none =>
      simp only [Option.map_none] at o1_post
      simp [← o1_post]
    | some leaf =>
      simp only [Option.map_some] at o1_post
      simp only [← o1_post]
      have hs1 := o1_post1 rfl
      have hN : params.N = 20#usize := by simp [global_simps]
      have hs1len : signature1.length = 7812 - offsetOts ⟨iter.start.val, hl⟩ - 1064 := by
        simp [Slice.length, hs1, hsig]; scalar_tac
      simp only [hN]
      step*
      · rw [hs1len, i_post, height_post]; scalar_tac
      · have hplen : path.length = 20 * Surface.Spec.height ⟨iter.start.val, hl⟩ := by
          simp [Slice.length, path_post, hs1, hsig, i_post, height_post]; scalar_tac
        step with fold_path_spec
          verify.verify_sized.closure.Insts.CoreOpsFunctionFnPairU32U32ArrayU822
          hashes S hS key (fun h i => (position ⟨iter.start.val, hl⟩ (u32 index)).treeNode h i)
          (tree_closure_spec key _ key_post) leaf key.leaf path _ hplen (by omega)
        have hleaf : key.leaf.val =
            (position ⟨iter.start.val, hl⟩ (u32 index)).leaf.toNat := by
          rw [← key_post.leaf]; rfl
        have hpath : (List.ofFn fun j : Fin (Surface.Spec.height ⟨iter.start.val, hl⟩) =>
            nodeAt (ofSlice path) (20 * j)) =
            (XmssSig.read (ofSlice sig) ⟨iter.start.val, hl⟩).path.toList := by
          simp only [XmssSig.read, Vector.toList_ofFn, nodeBytes]
          refine congrArg List.ofFn (funext fun j => ?_)
          have := j.isLt
          rw [show ofSlice path = ofList path.val from rfl, path_post,
            nodeAt_take _ _ _ (by rw [i_post, height_post]; omega), hs1, nodeAt_drop, hsig,
            nodeAt_drop, hoff1]
          congr 1; omega
        refine ⟨iter1, signature2, signed1, key.tree, rfl, hst, by simp_all, ?_, ?_,
          key_post.tree⟩
        · rw [path_post1, hs1, hsig, i_post, height_post, List.drop_drop, List.drop_drop, hoff1]
          congr 1; omega
        · rw [signed1_post, hleaf, hpath]
          rfl

/-! ## The layer loop -/

/-- The loop of the array comparison decides the equality of two byte lists of equal length. -/
theorem allM_eq (l1 l2 : List U8) (h : l1.length = l2.length) :
    List.allM (fun x : U8 × U8 => (ok (decide (x.1.val = x.2.val)) : Result Bool))
      (List.zip l1 l2) = ok (decide (l1 = l2)) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp_all [pure]
  | cons x xs ih =>
    cases l2 with
    | nil => simp at h
    | cons y ys =>
      have := ih ys (by simpa using h)
      by_cases hxy : x = y
      · subst hxy; simp_all
      · have : ¬ x.val = y.val := fun h => hxy (by scalar_tac)
        simp_all [pure]

/-- `==` on two Rust nodes decides their equality. -/
@[step]
theorem array_eq_spec (a b : Std.Array U8 20#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b
      ⦃ r => r = (node a == node b) ⦄ := by
  unfold core.array.equality.PartialEqArray.eq
  simp only [Std.Array.length_eq, ↓reduceIte]
  simp
  rw [allM_eq _ _ (by simp)]
  simp only [WP.spec_ok]
  by_cases hab : a = b
  · subst hab; simp
  · have : node a ≠ node b := fun h => hab (node_injective h)
    have : a.val ≠ b.val := fun h => hab (by rwa [Std.Array.eq_iff])
    simp_all

/-- The layer loop of `verify_sized`, from layer `iter.start`: it equals the remaining layers
of `verifySignature`. The `debug_assert!` holds because the reader is empty after layer 2. -/
theorem verify_sized_loop_spec (root : Std.Array U8 20#usize) (hashes : hash.Hashes) (S : Node)
    (hS : HashesRel hashes S) (sig : Slice U8) (hlen : sig.length = 7812)
    (iter : core.ops.range.Range Usize) (hstart : iter.start.val ≤ 3)
    (hend : iter.end = 3#usize) (signature : hash.Reader)
    (hsig : signature.val = sig.val.drop (layerOffset iter.start.val))
    (signed : Std.Array U8 20#usize) (index : U32) :
    verify.verify_sized_loop iter root hashes signature signed index ⦃ r =>
      r = layersFrom S (node root) (ofSlice sig) (3 - iter.start.val) (u32 index)
        (node signed) ⦄ := by
  unfold verify.verify_sized_loop
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range Usize × hash.Reader × Std.Array U8 20#usize ×
      U32) => 3 - q.1.start.val)
    (inv := fun (q : core.ops.range.Range Usize × hash.Reader × Std.Array U8 20#usize ×
      U32) =>
      q.1.start.val ≤ 3 ∧ q.1.end = 3#usize ∧
      q.2.1.val = sig.val.drop (layerOffset q.1.start.val) ∧
      layersFrom S (node root) (ofSlice sig) (3 - q.1.start.val) (u32 q.2.2.2) (node q.2.2.1) =
        layersFrom S (node root) (ofSlice sig) (3 - iter.start.val) (u32 index) (node signed))
  · rintro ⟨iter, signature, signed, index⟩ ⟨hstart, hend, hsig, heq⟩
    simp only at hstart hend hsig heq ⊢
    by_cases hlt : iter.start.val < 3
    · obtain ⟨ho1, ho2⟩ := layerOffset_eq ⟨iter.start.val, hlt⟩
      simp only at ho1 ho2
      rw [layersFrom_succ S (node root) (ofSlice sig) ⟨iter.start.val, hlt⟩] at heq
      apply WP.spec_mono (layer_body_spec root hashes S hS sig hlen ⟨iter.start.val, hlt⟩ iter
        rfl hend signature (by rw [hsig, ho1]) signed index)
      intro r hr
      generalize Id.run (xmssRootFromSig Hashes.blake2 S
        (position ⟨iter.start.val, hlt⟩ (u32 index)) (node signed)
        (XmssSig.read (ofSlice sig) ⟨iter.start.val, hlt⟩)) = X at hr heq
      cases X with
      | none =>
        simp only at hr heq
        subst hr
        simp only
        exact heq
      | some V =>
        simp only at hr heq
        obtain ⟨iter1, signature2, signed1, index1, rfl, h1, h2, h3, h4, h5⟩ := hr
        simp only
        refine ⟨⟨by omega, h2, by rw [h3, h1, ho2], ?_⟩, by omega⟩
        rw [h1, h4, h5]
        exact heq
    · have h3 : iter.start.val = 3 := by omega
      unfold verify.verify_sized_loop.body
      step
      have hge : ¬ iter.start.val < iter.end.val := by scalar_tac
      simp only [hge, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      have hempty : signature.length = 0 := by
        simp [Slice.length, hsig, h3, layerOffset]; scalar_tac
      simp only
      step*
      rw [b1_post, ← heq, h3]
      rfl
  · exact ⟨hstart, hend, hsig, rfl⟩

/-! ## `verify_sized` and `verify` -/

/-- `Hashes::new` holds the public seed in both fields. -/
@[step]
theorem Hashes.new_spec (pk_seed : Std.Array U8 20#usize) :
    hash.Hashes.new pk_seed ⦃ r => HashesRel r (node pk_seed) ⦄ := by
  have h : hash.Hashes.new pk_seed = ok { pk_seed := pk_seed, seeded := pk_seed } := by
    unfold hash.Hashes.new primitive.Seeded.new
    exact bind_ok _ _
  rw [h, WP.spec_ok]
  exact ⟨rfl, rfl⟩

/-- `HEIGHTS.len()` is 3. -/
theorem heights_len : (Std.Array.to_slice params.HEIGHTS).len = 3#usize := by
  have h : (Std.Array.to_slice params.HEIGHTS).len.val = 3 := by simp
  scalar_tac

/-- `verify_sized` equals the specification's `verify` on a public key of 40 bytes and a
signature of 7,812 bytes. -/
theorem verify_sized_spec (public_key : Std.Array U8 40#usize) (message : Slice U8)
    (signature : Std.Array U8 7812#usize) :
    verify.verify_sized public_key message signature ⦃ r =>
      r = Surface.Spec.Concrete.verify (ofArray public_key) (ofSlice message)
        (ofArray signature) ⦄ := by
  unfold verify.verify_sized
  have hN : params.N = 20#usize := by simp [global_simps]
  simp only [hN]
  step*
  · exact fun t => bits_lt _ _ 10
  · simp [Slice.length, a_post1, s2_post]
  · have hs3 : s3.len = 3#usize := by rw [s3_post, heights_len]
    have hS : node pk_seed = (pkOf public_key).S :=
      node_eq_nodeAt pk_seed public_key.val 0 (by simp [pk_seed_post, s_post, List.slice])
    have hroot : node root = (pkOf public_key).root :=
      node_eq_nodeAt root public_key.val 20 (by simp [root_post, s1_post])
    have hR : node a = nodeAt (ofArray signature) 0 :=
      node_eq_nodeAt a signature.val 0 (by simp [a_post, s2_post])
    rw [hs3]
    step with verify_sized_loop_spec root hashes (node pk_seed) hashes_post signature.to_slice
      (by simp)
    · rw [signed_post1, a_post1, s2_post, List.drop_drop]
      simp [layerOffset]
    · obtain ⟨sg, hsg⟩ : ∃ sg, Signature.decode (ofArray signature) = some sg := by
        simp [Signature.decode, signatureBytes_val]
      have hv := concrete_verify_eq (ofArray public_key) (ofSlice message) (ofArray signature)
        _ _ (decode_pk public_key) hsg
      have hproofs : (Vector.ofFn fun t : Fin 18 => ForsProof.read (ofSlice signature1)
          (220 * t)) = Vector.ofFn fun t : Fin 18 => ForsProof.read (ofArray signature)
          (20 + 220 * t) := by
        rw [show ofSlice signature1 = ofList signature1.val from rfl, a_post1, s2_post]
        simp only [Std.Array.val_to_slice, ForsProof_read_drop]
        rfl
      rw [hv, verifySignature_eq _ _ _ _ hsg, r_post, signed_post, hproofs, hS, hroot, ← hR,
        ← digest_post2, ofSlice_to_slice]
      rfl

/-- **Milestone V.** The Rust verifier equals the specification's verifier on every input. -/
theorem verify_refines : VerifyRefines := by
  intro pk m sig
  unfold verify.verify core.array.TryFromSharedArraySlice.try_from
  by_cases hpk : pk.len = 40#usize
  · by_cases hsig : sig.len = 7812#usize
    · simp only [hpk, hsig, ↓reduceDIte, bind_ok]
      rw [eq_ok_of_spec (verify_sized_spec _ m _)]
      simp [ofArray, ofSlice]
    · simp only [hpk, hsig, ↓reduceDIte, bind_ok]
      rw [verify_false pk m sig (Or.inr fun h => hsig (by scalar_tac))]
  · by_cases hsig : sig.len = 7812#usize <;>
      simp only [hpk, hsig, ↓reduceDIte, bind_ok] <;>
      rw [verify_false pk m sig (Or.inl fun h => hpk (by scalar_tac))]

end Refinement
