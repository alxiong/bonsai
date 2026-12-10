import Refinement.Hash

/-!
# Refinement of `src/wots.rs`

One lemma per extracted function of `src/wots.rs`: chains, the digit hash and its digits, the
digit sum, and the one-time public key recovered from a signature.
-/

namespace Refinement

open Aeneas Aeneas.Std Result ControlFlow
open Refinement.Bytes
open Surface.Spec
open zpq_blake2_160

/-- `wots::chain` equals `chain`, for every `from` and `to`. -/
@[step]
theorem chain_loop_spec (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (key : hash.Position) (p : Position) (hk : PosRel key p) (chain : Usize)
    (value : Std.Array U8 20#usize) (lo hi : U32) :
    wots.chain_loop { start := lo, «end» := hi } hashes key chain value ⦃ r =>
      node r = Id.run (Surface.Spec.chain Hashes.blake2 S p chain.val (node value)
        lo.val hi.val) ⦄ := by
  unfold wots.chain_loop
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range U32 × Std.Array U8 20#usize) =>
      hi.val - q.1.start.val)
    (inv := fun (q : core.ops.range.Range U32 × Std.Array U8 20#usize) =>
      q.1.end = hi ∧
      Id.run (Surface.Spec.chain Hashes.blake2 S p chain.val (node q.2) q.1.start.val hi.val) =
        Id.run (Surface.Spec.chain Hashes.blake2 S p chain.val (node value) lo.val hi.val))
  · rintro ⟨iter, v⟩ ⟨hend, heq⟩
    simp only at hend heq ⊢
    unfold wots.chain_loop.body
    step*
    · have hlt : ¬ iter.start.val < iter.end.val := by
        intro h; simp [h] at o_post; simp_all
      rw [← heq, chain_done _ _ _ _ _ _ (by scalar_tac)]
    · have hlt : iter.start.val < iter.end.val := by
        by_contra h; simp [h] at o_post; simp_all
      simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨ho, hst⟩ := o_post
      obtain rfl : step = iter.start := by simp_all
      refine ⟨by simp_all, ?_, by scalar_tac⟩
      rw [← heq, chain_succ S p chain.val (node v) iter.start.val hi.val (by scalar_tac), hst,
        value1_post]
      simp [Position.chainStep, hk.leaf, i_post, u32_cast_usize, toUInt32_val, addrType]
  · exact ⟨rfl, rfl⟩


/-- The Rust digit label is the specification's digit label. -/
theorem wots_label : ofSlice params.WOTS_LABEL = digitLabel := by
  simp only [global_simps]
  rfl

/-- `WOTS_CHAINS` evaluates to 53 without overflow. -/
theorem wots_chains : params.WOTS_CHAINS = ok 53#usize := by
  apply eq_ok_of_spec
  simp only [global_simps]
  step*

/-- `WOTS_MAX_DIGIT` evaluates to 7 without overflow. -/
theorem wots_max_digit : params.WOTS_MAX_DIGIT = ok 7#u32 := by
  apply eq_ok_of_spec
  simp only [global_simps]
  step*

/-- `wots::digit_hash` returns the 32-byte digest `digitDigest` for the counter bytes it is
given. -/
@[step]
theorem digit_hash_spec (seed : Std.Array U8 20#usize) (key : hash.Position) (p : Position)
    (hk : PosRel key p) (message : Std.Array U8 20#usize) (counter : Slice U8) :
    wots.digit_hash seed key message counter ⦃ r =>
      ofArray r = (digitDigest (node seed) p (node message) (ofSlice counter)).toArray ⦄ := by
  unfold wots.digit_hash primitive.blake2s_256
  step*
  simp_all [digitDigest, ofSlices_cons, ofSlices_nil, wots_label, Position.digitHash, hk.leaf,
    addrType]


/-- The closure of `wots::digits` reads the three bits of one digit. -/
theorem digits_closure_spec (c : Std.Array U8 32#usize) (i : Usize) (hi : i.val < 53) :
    wots.digits.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut c i
      ⦃ v g => v.val = bits (ofArray c) (1 + 3 * i.val) 3 ∧ g = c ⦄ := by
  unfold wots.digits.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
  simp only [global_simps]
  step*
  simp_all [Nat.mul_comm]

/-- `wots::digits` returns whether the leading bit of the digit hash G is zero, and the 53 digits
of G, for a counter whose four bytes are `be32 c`. -/
@[step]
theorem digits_spec (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (key : hash.Position) (p : Position) (hk : PosRel key p)
    (message : Std.Array U8 20#usize) (counter : Slice U8) (c : UInt32)
    (hc : ofSlice counter = be32 c) :
    wots.digits hashes key message counter ⦃ clear ds =>
      clear = isLeadingBitZero (Id.run (digitHash Hashes.blake2 S p (node message) c)) ∧
      ∀ i < 53, ds.val[i]!.val =
        digit (Id.run (digitHash Hashes.blake2 S p (node message) c)) i ⦄ := by
  unfold wots.digits
  simp only [global_simps]
  step
  step with core.array.from_fn.spec_stateless_getElem!
    (post := fun j (v : U32) => v.val = bits (ofArray digest) (1 + 3 * j) 3)
  · intro i hi
    exact digits_closure_spec digest i hi
  · step*
    rw [digitHash_eq]
    have hd : ofArray digest = (digitDigest S p (node message) (be32 c)).toArray := by
      rw [digest_post, hS.pk_seed, hc]
    refine ⟨?_, ?_⟩
    · have e := bits_first20 (digitDigest S p (node message) (be32 c)) (by decide) 0 1
        (by decide)
      have hi : i.val = bits (digitDigest S p (node message) (be32 c)).toArray 0 1 := by
        rw [i_post, s_post, ofSlice_to_slice, hd]
      simp only [isLeadingBitZero, e, ← hi, UScalar.eq_equiv]
      by_cases h0 : i.val = 0 <;> simp [h0]
    · intro j hj
      have := digits_post j hj
      rw [hd] at this
      simp only [Std.Array.getElem!_Nat_eq] at this
      rw [this]
      exact (bits_first20 _ (by decide) _ _ (by omega)).symm


/-- The loop of `wots::digit_sum`, from a state that holds the sum of the first digits. -/
theorem digit_sum_loop_spec (ds : Std.Array U32 53#usize) (dv : Nat → Nat)
    (hds : ∀ i < 53, ds.val[i]!.val = dv i) (hb : ∀ i, dv i ≤ 7) (sum : U32) (chain : Usize)
    (hc : chain.val ≤ 53) (hs : sum.val = ((List.range chain.val).map dv).sum)
    (hs' : sum.val ≤ 7 * chain.val) :
    wots.digit_sum_loop ds sum chain ⦃ r => r.val = ((List.range 53).map dv).sum ⦄ := by
  unfold wots.digit_sum_loop
  apply loop.spec_decr_nat
    (measure := fun (q : U32 × Usize) => 53 - q.2.val)
    (inv := fun (q : U32 × Usize) => q.2.val ≤ 53 ∧
      q.1.val = ((List.range q.2.val).map dv).sum ∧ q.1.val ≤ 7 * q.2.val)
  · rintro ⟨sum, chain⟩ ⟨hc, hs, hs'⟩
    simp only at hc hs hs' ⊢
    unfold wots.digit_sum_loop.body
    simp only [wots_chains, bind_ok]
    step*
    all_goals
      have hi1 : i1.val = dv chain.val := by
        have hlt : chain.val < ds.val.length := by scalar_tac
        rw [i1_post, ← hds _ (by scalar_tac), getElem!_pos ds.val chain.val hlt]
      have := hb chain.val
    · scalar_tac
    · refine ⟨by scalar_tac, ?_, by scalar_tac, by scalar_tac⟩
      rw [sum1_post, chain1_post, List.range_succ, List.map_append, List.sum_append, ← hs, hi1]
      simp
  · exact ⟨hc, hs, hs'⟩

/-- `wots::digit_sum` is the sum of the digits, for digits of at most 7. -/
@[step]
theorem digit_sum_spec (ds : Std.Array U32 53#usize) (dv : Nat → Nat)
    (hds : ∀ i < 53, ds.val[i]!.val = dv i) (hb : ∀ i, dv i ≤ 7) :
    wots.digit_sum ds ⦃ r => r.val = ((List.range 53).map dv).sum ⦄ :=
  digit_sum_loop_spec ds dv hds hb 0#u32 0#usize (by simp) (by simp) (by simp)


/-- `wots::compress_endpoints` equals T at the one-time public key address. -/
@[step]
theorem compress_endpoints_spec (hashes : hash.Hashes) (S : Node) (hS : HashesRel hashes S)
    (key : hash.Position) (p : Position) (hk : PosRel key p)
    (endpoints : Std.Array (Std.Array U8 20#usize) 53#usize) :
    wots.compress_endpoints hashes key endpoints ⦃ r =>
      node r = Id.run (Hashes.blake2.T S p.otsPublicKey (nodes endpoints.val)) ⦄ := by
  unfold wots.compress_endpoints
  step*
  simp_all [Position.otsPublicKey, hk.leaf, addrType]

/-- The loop of `wots::public_key_from_digits`, from a state that holds the first chain ends:
chain `j` ends at `chain` of the node at offset `20 j` of `sig0`, from digit `dv j` to step 7. -/
theorem public_key_from_digits_loop_spec (hashes : hash.Hashes) (S : Node)
    (hS : HashesRel hashes S) (key : hash.Position) (p : Position) (hk : PosRel key p)
    (ds : Std.Array U32 53#usize) (dv : Nat → Nat) (hds : ∀ i < 53, ds.val[i]!.val = dv i)
    (sig0 : Slice U8) (hlen : 1060 ≤ sig0.length)
    (iter : core.ops.range.Range Usize) (signature : hash.Reader)
    (endpoints : Std.Array (Std.Array U8 20#usize) 53#usize)
    (hend : iter.end = 53#usize) (hstart : iter.start.val ≤ 53)
    (hsig : signature.val = sig0.val.drop (20 * iter.start.val))
    (hinv : ∀ j < iter.start.val, node endpoints.val[j]! =
      Id.run (chain Hashes.blake2 S p j (nodeAt (ofSlice sig0) (20 * j)) (dv j) 7)) :
    wots.public_key_from_digits_loop iter hashes key ds signature endpoints ⦃ rest eps =>
      rest.val = sig0.val.drop 1060 ∧ ∀ j < 53, node eps.val[j]! =
        Id.run (chain Hashes.blake2 S p j (nodeAt (ofSlice sig0) (20 * j)) (dv j) 7) ⦄ := by
  unfold wots.public_key_from_digits_loop
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range Usize × hash.Reader ×
      Std.Array (Std.Array U8 20#usize) 53#usize) => 53 - q.1.start.val)
    (inv := fun (q : core.ops.range.Range Usize × hash.Reader ×
      Std.Array (Std.Array U8 20#usize) 53#usize) =>
      q.1.end = 53#usize ∧ q.1.start.val ≤ 53 ∧
      q.2.1.val = sig0.val.drop (20 * q.1.start.val) ∧
      ∀ j < q.1.start.val, node q.2.2.val[j]! =
        Id.run (chain Hashes.blake2 S p j (nodeAt (ofSlice sig0) (20 * j)) (dv j) 7))
  · rintro ⟨iter, signature, endpoints⟩ ⟨hend, hstart, hsig, hinv⟩
    simp only at hend hstart hsig hinv ⊢
    unfold wots.public_key_from_digits_loop.body
    simp only [wots_max_digit, bind_ok]
    step
    by_cases hlt : iter.start.val < iter.end.val
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      have hlt' : iter.start.val < 53 := by scalar_tac
      have hslen : signature.length = sig0.length - 20 * iter.start.val := by
        simp [Slice.length, hsig]
      step*
      · rw [hslen]; scalar_tac
      · have ha : node a = nodeAt (ofSlice sig0) (20 * iter.start.val) :=
          node_eq_nodeAt a sig0.val _ (by rw [a_post, hsig])
        have hi : i.val = dv iter.start.val := by
          have hl : iter.start.val < ds.val.length := by scalar_tac
          rw [i_post, ← hds _ hlt', getElem!_pos ds.val _ hl]
        refine ⟨by simp_all, by scalar_tac, ?_, ?_, by scalar_tac⟩
        · rw [a_post1, hsig, hst, List.drop_drop]
          congr 1
        · intro j hj
          have hl : iter.start.val < endpoints.val.length := by scalar_tac
          by_cases hje : j = iter.start.val
          · subst hje
            rw [a2_post, Std.Array.set_val_eq, getElem!_set_self _ _ _ hl, a1_post, ha, hi]
          · rw [a2_post, Std.Array.set_val_eq, getElem!_set_ne _ _ _ _ (Ne.symm hje)]
            exact hinv j (by scalar_tac)
    · simp only [hlt, ↓reduceIte] at o_post
      obtain ⟨rfl, hst⟩ := o_post
      have h53 : iter.start.val = 53 := by scalar_tac
      step*
  · exact ⟨hend, hstart, hsig, hinv⟩

/-- `wots::public_key_from_digits` is the one-time public key of the 53 chain ends, and it
consumes the 53 chain values. -/
@[step]
theorem public_key_from_digits_spec (hashes : hash.Hashes) (S : Node)
    (hS : HashesRel hashes S) (key : hash.Position) (p : Position) (hk : PosRel key p)
    (ds : Std.Array U32 53#usize) (dv : Nat → Nat) (hds : ∀ i < 53, ds.val[i]!.val = dv i)
    (signature : hash.Reader) (hlen : 1060 ≤ signature.length) :
    wots.public_key_from_digits hashes key ds signature ⦃ a rest =>
      node a = Id.run (otsPublicKey Hashes.blake2 S p (Vector.ofFn fun i : Fin 53 =>
        Id.run (chain Hashes.blake2 S p i (nodeAt (ofSlice signature) (20 * i)) (dv i) 7))) ∧
      rest.val = signature.val.drop 1060 ⦄ := by
  unfold wots.public_key_from_digits
  simp only [wots_chains, bind_ok]
  step with public_key_from_digits_loop_spec hashes S hS key p hk ds dv hds signature hlen
  · simp
  · step*
    refine ⟨?_, s_post⟩
    rw [a1_post, nodes_eq_ofFn endpoints1 _ s_post1]
    rfl

/-- `wots::public_key_from_signature` equals `otsPublicKeyFromSig` on the counter and the 53
chain values at the front of the reader. When it accepts, it consumes these 1,064 bytes. -/
@[step]
theorem public_key_from_signature_spec (hashes : hash.Hashes) (S : Node)
    (hS : HashesRel hashes S) (key : hash.Position) (p : Position) (hk : PosRel key p)
    (message : Std.Array U8 20#usize) (signature : hash.Reader)
    (hlen : 1064 ≤ signature.length) :
    wots.public_key_from_signature hashes key message signature ⦃ o rest =>
      o.map node = Id.run (otsPublicKeyFromSig Hashes.blake2 S p (node message)
        (be32At (ofSlice signature) 0)
        (Vector.ofFn fun i : Fin 53 => nodeAt (ofSlice signature) (4 + 20 * i))) ∧
      (o.isSome → rest.val = signature.val.drop 1064) ⦄ := by
  unfold wots.public_key_from_signature
  simp only [global_simps]
  step
  step with digits_spec hashes S hS key p hk message s (be32At (ofSlice signature) 0)
  · rw [show ofSlice signature = ofList signature.val from rfl,
      be32_be32At _ 0 (by scalar_tac)]
    simp [ofSlice, s_post]
  · generalize hG : Id.run (digitHash Hashes.blake2 S p (node message)
      (be32At (ofSlice signature) 0)) = G at clear_post clear_post1
    have hspec : Id.run (otsPublicKeyFromSig Hashes.blake2 S p (node message)
        (be32At (ofSlice signature) 0)
        (Vector.ofFn fun i : Fin 53 => nodeAt (ofSlice signature) (4 + 20 * i))) =
        if qualifies G then some (Id.run (otsPublicKey Hashes.blake2 S p
          (Vector.ofFn fun i : Fin 53 => Id.run (chain Hashes.blake2 S p i
            (nodeAt (ofSlice signature) (4 + 20 * i)) (digit G i) 7)))) else none := by
      simp only [otsPublicKeyFromSig, Id.run_bind, hG]
      split <;> simp
    rw [hspec]
    have hb : ∀ i, digit G i ≤ 7 := fun i => by
      have : digit G i < 2 ^ 3 := bits_lt G.toArray _ _
      omega
    by_cases hclear : clear = true
    · simp only [hclear, ↓reduceIte]
      step with digit_sum_spec digits (digit G) clear_post1 hb
      by_cases hsum : i = 232#u32
      · simp only [hsum, ↓reduceIte]
        step with public_key_from_digits_spec hashes S hS key p hk digits (digit G) clear_post1
          signature1
        have hq : qualifies G = true := by
          simp [qualifies, ← clear_post, hclear, digits_sum, ← i_post, hsum]
        have hn : ∀ i : Fin 53, nodeAt (ofSlice signature1) (20 * i) =
            nodeAt (ofSlice signature) (4 + 20 * i) := fun i => by
          rw [show ofSlice signature1 = ofList signature1.val from rfl, s_post1, nodeAt_drop]
          rfl
        simp only [hq, ↓reduceIte, Option.map_some, a_post, hn, true_and]
        intro _
        rw [a_post1, s_post1, List.drop_drop]
      · have hq : qualifies G = false := by
          have : i.val ≠ 232 := fun h => hsum (by scalar_tac)
          simp [qualifies, digits_sum, ← i_post, this]
        simp [hsum, hq]
    · have hq : qualifies G = false := by
        simp [qualifies, ← clear_post, hclear]
      simp [hclear, hq]

end Refinement
