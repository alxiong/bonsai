import Bonsai.Ots
import Roadmap.Attr

/-!
# Functional theorems

Completeness, determinism, sizes and layout, pruning masks.

Plan: `fv/plans/lemmas.md` (functional theorems).

The theorems are about the specification with any deterministic hash family (`Hashes Id`) and
need no cryptographic assumption. A statement about a computation in `Id` is written with
`Id.run`.

- Completeness in both modes: a signature that `sign` returns under a key of `keyGen` verifies,
  as decoded fields (`sign_complete`) and as bytes (`verify_sign`).
- Signing is deterministic (`sign_deterministic`).
- The verifier does not depend on the key mode (`verify_mode_independent`,
  `verify_sign_both_modes`).
- Sizes: a signature is 7,812 bytes and a public key 40 (`signature_size`, `publicKey_size`).
  The offsets of the fields and the codec round trip are in `Bonsai/SpecLemmas.lean` (Codec).
- Pruning mask: `isLive_iff` in `Bonsai/SpecLemmas.lean` (Positions).

The agreement of each part of the verifier with the signer (FORS, one-time signature, XMSS layer)
comes first.
-/

namespace Bonsai.Functional

open Surface.Spec Bonsai.SpecLemmas Bonsai.Ots

variable (H : Hashes Id)

/-! ## Agreement of the verifier with the signer -/

/-- FORS: the public key that the verifier recovers from the proofs of `forsSign` is the public
key that `forsSign` returns, for indices below `2^10`. -/
theorem forsPublicKeyFromSig_forsSign (k : Seeds) (p : Position) (indices : Vector Nat 18)
    (hlt : ∀ (t : Nat) (ht : t < 18), indices[t] < 2 ^ forsHeight) :
    (forsPublicKeyFromSig H k.S p indices (forsSign H k p indices).run.2).run =
      (forsSign H k p indices).run.1 := by
  rw [forsPublicKeyFromSig_run, forsSign_fst]
  have hroots : (Vector.ofFn fun t : Fin 18 =>
      (forsRootFromProof H k.S p t indices[t] (forsSign H k p indices).run.2[t]).run) =
      Vector.ofFn fun t : Fin 18 => (forsTree H k p t indices[t]).run.1 := by
    apply Vector.ext
    intro t ht
    rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
    show (forsRootFromProof H k.S p t indices[t] (forsSign H k p indices).run.2[t]).run =
      (forsTree H k p t indices[t]).run.1
    rw [forsRootFromProof_run, forsSign_snd_getElem H k p indices t ht, forsTree_run, subtree_fst]
    have h := foldPath_subtree (forsLeafNode H k p) (forsParent H k.S p) indices[t] forsHeight t
    rw [Nat.mod_eq_of_lt (hlt t ht)] at h
    exact h
  rw [hroots]

/-- One-time signature: the public key that the verifier recovers from a signature of `otsSign`
is the one-time public key at the position, the leaf of the hypertree. -/
theorem otsPublicKeyFromSig_otsSign (k : Seeds) (p : Position) (V : Node) (c : UInt32)
    (values : Vector Node 53) (h : (otsSign H k p V).run = some (c, values)) :
    (otsPublicKeyFromSig H k.S p V c values).run = some (otsLeaf H k p).run := by
  obtain ⟨ds, hc, rfl⟩ := (otsSign_eq_some H k p V c values).mp h
  obtain ⟨hq, rfl, -⟩ := (otsCounter_eq_some H k.S p V c ds).mp hc
  rw [otsPublicKeyFromSig_run, ite_eq_left hq, otsLeaf_run]
  have hends : (Vector.ofFn fun i : Fin 53 =>
      (chain H k.S p i
        (Vector.ofFn fun i : Fin 53 =>
          (otsChainValue H k p i (digits (digitHash H k.S p V c).run)[i]).run)[i]
        (digit (digitHash H k.S p V c).run i) chainSteps).run) =
      Vector.ofFn fun i : Fin 53 => (otsChainValue H k p i chainSteps).run := by
    apply Vector.ext
    intro i hi
    rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
    show (chain H k.S p i
        (Vector.ofFn fun i : Fin 53 =>
          (otsChainValue H k p i (digits (digitHash H k.S p V c).run)[i]).run)[i]
        (digit (digitHash H k.S p V c).run i) chainSteps).run =
      (otsChainValue H k p i chainSteps).run
    rw [Vector.getElem_ofFn]
    show (chain H k.S p i
        (otsChainValue H k p i (digits (digitHash H k.S p V c).run)[i]).run
        (digit (digitHash H k.S p V c).run i) chainSteps).run =
      (otsChainValue H k p i chainSteps).run
    rw [getElem_digits _ i hi, otsChainValue_run, otsChainValue_run]
    exact chain_chain H k.S p i _ (Nat.zero_le _)
      (Nat.le_of_lt_succ (digit_lt (digitHash H k.S p V c).run i))
  rw [hends]

/-- XMSS: the root that the verifier recovers from a layer of `xmssSign` is the root that
`xmssSign` returns, when the leaf of the position is a leaf of the tree and the key builds it. -/
theorem xmssRootFromSig_xmssSign (k : Seeds) (p : Position) (V : Node)
    (sig : XmssSig (height p.layer)) (root : Node)
    (h : (xmssSign H k p V).run = some (sig, root))
    (hleaf : p.leaf.toNat < 2 ^ height p.layer)
    (hbuilt : p.leaf.toNat < 2 ^ builtHeight k.mode p.layer) :
    (xmssRootFromSig H k.S p V sig).run = some root := by
  obtain ⟨hots, hpath, rfl⟩ := (xmssSign_eq_some H k p V sig root).mp h
  rw [xmssRootFromSig_run, otsPublicKeyFromSig_otsSign H k p V _ _ hots, Option.map_some, hpath,
    foldPath_xmssTree H k p hleaf hbuilt]

/-! ## Completeness -/

/-- A signing key is well formed when its `PK.root` is the root of the top tree of its seeds:
layer 2, tree 0. Every key of `keyGen` is well formed. -/
def WellFormed (sk : SecretKey) : Prop := sk.root = (xmssRoot H sk.toSeeds 2 0).run

/-- `keyGen` returns a well-formed key. -/
theorem keyGen_wellFormed (K : Vector UInt8 40) (S : Node) (mode : Mode) :
    WellFormed H (keyGen H K S mode).run := rfl

/-- `keyGen` returns a key of the given mode. -/
theorem keyGen_mode (K : Vector UInt8 40) (S : Node) (mode : Mode) :
    (keyGen H K S mode).run.mode = mode := rfl

/-- `keyGen` returns a key with the given public seed. -/
theorem keyGen_S (K : Vector UInt8 40) (S : Node) (mode : Mode) :
    (keyGen H K S mode).run.S = S := rfl

/-- Completeness for the signature of `signDetail`, under any well-formed key of either mode. -/
theorem verifySignature_signDetail (sk : SecretKey) (hsk : WellFormed H sk) (M : Bytes)
    (d : SignDetail) (h : (signDetail H sk M).run = some d) :
    (verifySignature H sk.publicKey M d.signature).run = true := by
  have htop := signDetail_topRoot H sk M d h
  obtain ⟨D, hfr, hJ, hfi, hfs, h0, h1, h2⟩ := signDetail_eq_some H sk M d h
  obtain ⟨-, hD, hacc⟩ := findRandomizer_eq_some H sk M _ _ D hfr
  rw [← hsk] at htop
  rw [htop] at h2
  rw [hfi] at hfs
  rw [← hJ] at hacc
  have e0 : (forsPublicKeyFromSig H sk.toSeeds.S (pathPosition d.J 0) (forsIndices D)
      d.signature.fors).run = d.forsPublicKey := by
    have := forsPublicKeyFromSig_forsSign H sk.toSeeds (pathPosition d.J 0) (forsIndices D)
      (fun t ht => getElem_forsIndices_lt D t ht)
    rw [hfs] at this
    exact this
  have r0 := xmssRootFromSig_xmssSign H sk.toSeeds (pathPosition d.J 0) _ _ _ h0
    (pathPosition_leaf_lt d.J 0) (acceptsPosition_leaf_lt _ _ hacc 0)
  have r1 := xmssRootFromSig_xmssSign H sk.toSeeds (pathPosition d.J 1) _ _ _ h1
    (pathPosition_leaf_lt d.J 1) (acceptsPosition_leaf_lt _ _ hacc 1)
  have r2 := xmssRootFromSig_xmssSign H sk.toSeeds (pathPosition d.J 2) _ _ _ h2
    (pathPosition_leaf_lt d.J 2) (acceptsPosition_leaf_lt _ _ hacc 2)
  rw [← e0] at r0
  rw [hJ] at r0 r1 r2
  subst hD
  exact (verifySignature_eq_true_iff H sk.publicKey M d.signature).mpr
    ⟨d.layerRoots[0], d.layerRoots[1], r0, r1, r2⟩

/-- Completeness for decoded signatures, under any well-formed key of either mode. -/
theorem verifySignature_sign (sk : SecretKey) (hsk : WellFormed H sk) (M : Bytes)
    (sig : Signature) (h : (sign H sk M).run = some sig) :
    (verifySignature H sk.publicKey M sig).run = true := by
  obtain ⟨d, hd, rfl⟩ := (sign_eq_some H sk M sig).mp h
  exact verifySignature_signDetail H sk hsk M d hd

/-- **Completeness, both modes.** For every secret `K`, public seed `S`, mode and message `M`:
a signature that `sign` returns under the key of `keyGen` is accepted by `verifySignature` under
its public key. -/
theorem sign_complete (K : Vector UInt8 40) (S : Node) (mode : Mode) (M : Bytes)
    (sig : Signature) (h : (sign H (keyGen H K S mode).run M).run = some sig) :
    (verifySignature H (keyGen H K S mode).run.publicKey M sig).run = true :=
  verifySignature_sign H _ (keyGen_wellFormed H K S mode) M sig h

/-- **Completeness, both modes, on bytes.** For every secret `K`, public seed `S`, mode and
message `M`: the 7,812 bytes of a signature that `sign` returns under the key of `keyGen` are
accepted by `verify` under the 40 bytes of its public key. -/
@[roadmap "FUNC"]
theorem verify_sign (K : Vector UInt8 40) (S : Node) (mode : Mode) (M : Bytes)
    (sig : Signature) (h : (sign H (keyGen H K S mode).run M).run = some sig) :
    (verify H (keyGen H K S mode).run.publicKey.encode M sig.encode).run = true := by
  rw [verify_encode]
  exact sign_complete H K S mode M sig h

/-! ## Sizes -/

/-- The encoding of a signature is 7,812 bytes. -/
theorem signature_size (sig : Signature) : sig.encode.size = 7812 := Signature.size_encode sig

/-- The encoding of a public key is 40 bytes. -/
theorem publicKey_size (pk : PublicKey) : pk.encode.size = 40 := PublicKey.size_encode pk

/-! ## Determinism -/

/-- Signing is deterministic: `sign` is a function of the hash family, the key and the message.
In the monad `Id` this holds by construction. -/
theorem sign_deterministic (sk : SecretKey) (M : Bytes) (sig₁ sig₂ : Signature)
    (h₁ : (sign H sk M).run = some sig₁) (h₂ : (sign H sk M).run = some sig₂) : sig₁ = sig₂ :=
  Option.some.inj (h₁.symm.trans h₂)

/-- Key generation is deterministic in the same sense. -/
theorem keyGen_deterministic (K : Vector UInt8 40) (S : Node) (mode : Mode) (sk₁ sk₂ : SecretKey)
    (h₁ : (keyGen H K S mode).run = sk₁) (h₂ : (keyGen H K S mode).run = sk₂) : sk₁ = sk₂ :=
  h₁.symm.trans h₂

/-! ## The verifier does not depend on the key mode -/

/-- The public key of a signing key does not contain its mode. -/
theorem publicKey_mode (sk : SecretKey) (mode : Mode) :
    ({ sk with mode := mode } : SecretKey).publicKey = sk.publicKey := rfl

/-- The verifier does not depend on the key mode. `verify` takes the public key, the message and
the signature, and the public key holds only `S` and `PK.root`: for two signing keys of any modes
with the same `S` and `PK.root`, `verify` computes the same function. -/
theorem verify_mode_independent (sk₁ sk₂ : SecretKey) (hS : sk₁.S = sk₂.S)
    (hroot : sk₁.root = sk₂.root) (M sig : Bytes) :
    (verify H sk₁.publicKey.encode M sig).run = (verify H sk₂.publicKey.encode M sig).run := by
  have h : sk₁.publicKey = sk₂.publicKey := by
    simp only [SecretKey.publicKey, hS, hroot]
  rw [h]

/-- One verifier for both modes: the signatures of a regular key and of a custody key are
accepted by the same function `verify`, which has no mode argument. This is `verify_sign` at the
two modes. -/
theorem verify_sign_both_modes (K : Vector UInt8 40) (S : Node) (M : Bytes) :
    (∀ sig, (sign H (keyGen H K S .regular).run M).run = some sig →
      (verify H (keyGen H K S .regular).run.publicKey.encode M sig.encode).run = true) ∧
    (∀ sig, (sign H (keyGen H K S .custody).run M).run = some sig →
      (verify H (keyGen H K S .custody).run.publicKey.encode M sig.encode).run = true) :=
  ⟨fun sig h => verify_sign H K S .regular M sig h, fun sig h => verify_sign H K S .custody M sig h⟩

end Bonsai.Functional
