import Bonsai.Cells
import Bonsai.Bits

/-!
# Congruence of the honest computations over cells

The honest computations over cells (`Bonsai/Cells.lean`) use the hash family only for the public
roles, and the cells only through the reads that they make. So two hash families that agree on
the public roles, with two sets of cells that agree on the cells that are read, give the same
roots, the same honest structure and the same signatures.

Plan: `fv/plans/proof-direct.md` (the hidden-input events); `fv/plans/roadblocks.md` (RB-R2).

- `PubSim H H' S prf`: the hash family `H'` agrees with `H` on the roles G, H, T, I and D under
  the public seed `S`, and on the derived siblings and the randomizers under the key `prf`.
  Nothing is asked of F.
- `Cells.xmssRoot_congr`: the root of a tree depends on the cells only through the chain ends.
- `Cells.structureOn_congr`: the honest structure depends on the cells only through the chain
  ends, the FORS leaves and the effects of the reads of FORS secrets. The values of the FORS
  secrets that it reads are dropped (`Cells.forsSign_fst`).
- `Cells.sign_congr`: signing depends on the chain values only at steps up to `chainSteps`
  (`otsCounter_clamp`, `Cells.otsSign_clamp`), and on the key only through the mode, the public
  seed, SK.prf and the root.

Everything here holds in every lawful monad. There is no oracle and no probability.
-/

namespace Bonsai

open Surface.Spec

variable {m : Type → Type} [Monad m]

/-- `H'` agrees with `H` on the public roles under the public seed `S` and the key `prf`. -/
structure PubSim (H H' : Hashes m) (S prf : Node) : Prop where
  /-- The digit hash. -/
  roleG : ∀ (A : Address) (V : Node) (c : UInt32), H'.G S A V c = H.G S A V c
  /-- H. -/
  roleH : ∀ (A : Address) (L R : Node), H'.H S A L R = H.H S A L R
  /-- T. -/
  roleT : ∀ (A : Address) (X : Array Node), H'.T S A X = H.T S A X
  /-- The first digest stage. -/
  roleI : ∀ (R : Node) (pk : PublicKey) (M : Bytes), H'.I R pk M = H.I R pk M
  /-- The digest. -/
  roleD : ∀ (R : Node) (digestI : Vector UInt8 64), H'.D R S digestI = H.D R S digestI
  /-- The derived siblings. -/
  sibling : ∀ A : Address, H'.sibling prf S A = H.sibling prf S A
  /-- The randomizers. -/
  randomizer : ∀ (M : Bytes) (c : UInt32), H'.randomizer prf S M c = H.randomizer prf S M c

/-- A hash family agrees with itself. -/
theorem PubSim.refl (H : Hashes m) (S prf : Node) : PubSim H H S prf :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ => rfl, fun _ _ => rfl⟩

/-! ## The public roles -/

namespace PubSim

variable {H H' : Hashes m} {S prf : Node}

/-- The one-time public keys agree. -/
theorem otsPublicKey_eq (h : PubSim H H' S prf) (p : Position) (ends : Vector Node 53) :
    otsPublicKey H' S p ends = otsPublicKey H S p ends := by
  simp only [otsPublicKey, h.roleT]

/-- The parents of tree nodes agree. -/
theorem treeParent_eq (h : PubSim H H' S prf) (p : Position) :
    treeParent H' S p = treeParent H S p := by
  funext j i L R
  simp only [treeParent, h.roleH]

/-- The derived siblings agree. -/
theorem derivedSibling_eq (h : PubSim H H' S prf) (p : Position) :
    derivedSibling H' S prf p = derivedSibling H S prf p := by
  funext j
  simp only [derivedSibling, h.sibling]

/-- The parents of FORS nodes agree. -/
theorem forsParent_eq (h : PubSim H H' S prf) (p : Position) :
    forsParent H' S p = forsParent H S p := by
  funext j i L R
  simp only [forsParent, h.roleH]

/-- The FORS public keys agree. -/
theorem forsPublicKey_eq (h : PubSim H H' S prf) (p : Position) (roots : Vector Node 18) :
    forsPublicKey H' S p roots = forsPublicKey H S p roots := by
  simp only [forsPublicKey, h.roleT]

/-- The digit hashes agree. -/
theorem digitHash_eq (h : PubSim H H' S prf) (p : Position) (V : Node) (c : UInt32) :
    digitHash H' S p V c = digitHash H S p V c := by
  simp only [digitHash, h.roleG]

/-- The attempts of the counter search agree. -/
theorem otsAttempt_eq (h : PubSim H H' S prf) (p : Position) (V : Node) :
    otsAttempt H' S p V = otsAttempt H S p V := by
  funext c
  simp only [otsAttempt, h.digitHash_eq]

/-- The counter searches agree. -/
theorem otsCounter_eq (h : PubSim H H' S prf) (p : Position) (V : Node) :
    otsCounter H' S p V = otsCounter H S p V := by
  simp only [otsCounter, h.otsAttempt_eq]

/-- The message digests agree. -/
theorem messageDigest_eq (h : PubSim H H' S prf) (R root : Node) (M : Bytes) :
    messageDigest H' R { S, root } M = messageDigest H R { S, root } M := by
  simp only [messageDigest, h.roleI, h.roleD]

end PubSim

variable [LawfulMonad m]

/-! ## Vectors of computations -/

/-- Mapping the entries of `Vector.ofFnM` is `Vector.ofFnM` of the mapped computations. -/
theorem map_ofFnM {α β : Type} {n : ℕ} (f : α → β) (g : Fin n → m α) :
    Vector.map f <$> Vector.ofFnM g = Vector.ofFnM fun i => f <$> g i := by
  induction n with
  | zero => simp only [Vector.ofFnM_zero, map_pure, Vector.map_empty]
  | succ n ih =>
    simp only [Vector.ofFnM_succ, ← ih, map_bind, map_pure, Vector.map_push, bind_map_left]

/-! ## Digits are at most the number of chain steps -/

/-- The digits cut at `chainSteps`. -/
def clamp (d : Vector ℕ 53) : Vector ℕ 53 := d.map (min · chainSteps)

/-- A cut digit is at most `chainSteps`. -/
theorem clamp_getElem_le (d : Vector ℕ 53) (i : Fin 53) : (clamp d)[i] ≤ chainSteps := by
  simp only [clamp, Fin.getElem_fin, Vector.getElem_map]
  exact Nat.min_le_right _ _

/-- Cutting the digits of a digit hash changes nothing. -/
theorem clamp_digits (G : Node) : clamp (digits G) = digits G := by
  apply Vector.ext
  intro i hi
  simp only [clamp, Vector.getElem_map, getElem_digits G i hi]
  exact Nat.min_eq_left (digit_le G i)

/-- An attempt of the counter search gives cut digits. -/
theorem otsAttempt_clamp (H : Hashes m) (S : Node) (p : Position) (V : Node) (c : UInt32) :
    Option.map clamp <$> otsAttempt H S p V c = otsAttempt H S p V c := by
  simp only [otsAttempt, map_bind, map_pure]
  refine bind_congr fun G => ?_
  split <;> simp only [Option.map_some, Option.map_none, clamp_digits]

/-- Mapping the results of a counter search is the search over the mapped attempts. -/
theorem map_searchFrom {α β : Type} (f : α → β) (attempt : UInt32 → m (Option α)) (fuel : ℕ)
    (c : UInt32) :
    Option.map (Prod.map id f) <$> searchFrom attempt fuel c =
      searchFrom (fun c => Option.map f <$> attempt c) fuel c := by
  induction fuel generalizing c with
  | zero => simp only [searchFrom, map_pure, Option.map_none]
  | succ fuel ih =>
    simp only [searchFrom, map_bind, bind_map_left]
    refine bind_congr fun r => ?_
    cases r with
    | none => exact ih (c + 1)
    | some a => simp only [Option.map_some, map_pure, Prod.map_apply, id_eq]

/-- The counter search gives cut digits. -/
theorem otsCounter_clamp (H : Hashes m) (S : Node) (p : Position) (V : Node) :
    Option.map (Prod.map id clamp) <$> otsCounter H S p V = otsCounter H S p V := by
  simp only [otsCounter, smallestCounter, map_searchFrom, otsAttempt_clamp]

namespace Cells

variable {H H' : Hashes m} {C C' : Cells m} {k k' : Seeds}

/-! ## Trees -/

omit [LawfulMonad m] in
/-- A one-time public key over cells depends on the cells only through the chain ends. -/
theorem otsLeaf_congr {S prf : Node} (hH : PubSim H H' S prf)
    (hend : ∀ p i, C'.chainValue p i chainSteps = C.chainValue p i chainSteps) (p : Position) :
    otsLeaf H' C' S p = otsLeaf H C S p := by
  simp only [otsLeaf, hend, hH.otsPublicKey_eq]

omit [LawfulMonad m] in
/-- A tree over cells depends on the cells only through the chain ends. -/
theorem xmssTree_congr (hH : PubSim H H' k.S k.skPrf) (hmode : k'.mode = k.mode)
    (hS : k'.S = k.S) (hprf : k'.skPrf = k.skPrf)
    (hend : ∀ p i, C'.chainValue p i chainSteps = C.chainValue p i chainSteps) (p : Position) :
    xmssTree H' C' k' p = xmssTree H C k p := by
  simp only [xmssTree, hmode, hS, hprf, otsLeaf_congr hH hend, hH.treeParent_eq,
    hH.derivedSibling_eq]

omit [LawfulMonad m] in
/-- The root of a tree over cells depends on the hash family only through the public roles, on
the cells only through the chain ends, and on the seeds only through mode, public seed and
SK.prf. -/
theorem xmssRoot_congr {H H' : Hashes m} {C C' : Cells m} {k k' : Seeds}
    (hH : PubSim H H' k.S k.skPrf) (hmode : k'.mode = k.mode) (hS : k'.S = k.S)
    (hprf : k'.skPrf = k.skPrf)
    (hend : ∀ p i, C'.chainValue p i chainSteps = C.chainValue p i chainSteps)
    (layer : Fin 3) (tree : UInt32) :
    Cells.xmssRoot H' C' k' layer tree = Cells.xmssRoot H C k layer tree := by
  simp only [xmssRoot, xmssTree_congr hH hmode hS hprf hend]

/-! ## FORS -/

omit [LawfulMonad m] in
/-- A FORS tree over cells depends on the cells only through the FORS leaves. -/
theorem forsTree_congr (hH : PubSim H H' k.S k.skPrf) (hS : k'.S = k.S)
    (hleaf : ∀ p x, C'.forsLeaf p x = C.forsLeaf p x) (p : Position) (t index : ℕ) :
    forsTree H' C' k' p t index = forsTree H C k p t index := by
  have hl : C'.forsLeaf p = C.forsLeaf p := funext (hleaf p)
  simp only [forsTree, hS, hl, hH.forsParent_eq]

omit [LawfulMonad m] in
/-- A FORS signature over cells depends on the cells only through the FORS leaves and the FORS
secrets. -/
theorem forsSign_congr (hH : PubSim H H' k.S k.skPrf) (hS : k'.S = k.S)
    (hleaf : ∀ p x, C'.forsLeaf p x = C.forsLeaf p x)
    (hsec : ∀ p x, C'.forsSecret p x = C.forsSecret p x) (p : Position)
    (indices : Vector ℕ 18) :
    forsSign H' C' k' p indices = forsSign H C k p indices := by
  simp only [forsSign, hS, forsTree_congr hH hS hleaf, hsec, hH.forsPublicKey_eq]

/-- **The FORS public key over cells drops the values of the FORS secrets.** It is computed from
the roots of the eighteen trees. The secrets are read, and their values are not used. -/
theorem forsSign_fst (H : Hashes m) (C : Cells m) (k : Seeds) (p : Position)
    (indices : Vector ℕ 18) :
    (·.1) <$> forsSign H C k p indices =
      (Vector.ofFnM fun t : Fin 18 =>
        forsTree H C k p t indices[t] >>= fun tree =>
          (fun _ => tree.1) <$>
            ((fun _ => ()) <$> C.forsSecret p (2 ^ forsHeight * t + indices[t]))) >>=
        forsPublicKey H k.S p := by
  have e := map_ofFnM (fun x : Node × ForsProof => x.1) fun t : Fin 18 => do
    let (root, path) ← forsTree H C k p t indices[t]
    let secret ← C.forsSecret p (2 ^ forsHeight * t + indices[t])
    return (root, ({ secret, path } : ForsProof))
  simp only [map_bind, bind_pure_comp, Functor.map_map] at e
  simp only [forsSign, map_bind, bind_pure_comp, id_map', Functor.map_map]
  rw [← e, bind_map_left]

/-- The FORS public key over cells depends on the cells only through the FORS leaves and the
effects of the reads of FORS secrets. -/
theorem forsSign_fst_congr (hH : PubSim H H' k.S k.skPrf) (hS : k'.S = k.S)
    (hleaf : ∀ p x, C'.forsLeaf p x = C.forsLeaf p x)
    (hsecret : ∀ p x, (fun _ => ()) <$> C'.forsSecret p x = (fun _ => ()) <$> C.forsSecret p x)
    (p : Position) (indices : Vector ℕ 18) :
    (·.1) <$> forsSign H' C' k' p indices = (·.1) <$> forsSign H C k p indices := by
  have hpk : forsPublicKey H' k.S p = forsPublicKey H k.S p := funext (hH.forsPublicKey_eq p)
  simp only [forsSign_fst, hS, forsTree_congr hH hS hleaf, hsecret, hpk]

/-- A computation after a FORS signature whose result it drops depends on the cells only through
the FORS leaves and the effects of the reads of FORS secrets. -/
theorem forsSign_bind_congr {α : Type} (hH : PubSim H H' k.S k.skPrf) (hS : k'.S = k.S)
    (hleaf : ∀ p x, C'.forsLeaf p x = C.forsLeaf p x)
    (hsecret : ∀ p x, (fun _ => ()) <$> C'.forsSecret p x = (fun _ => ()) <$> C.forsSecret p x)
    (p : Position) (indices : Vector ℕ 18) (rest : m α) :
    (forsSign H' C' k' p indices >>= fun _ => rest) =
      (forsSign H C k p indices >>= fun _ => rest) := by
  have e : ∀ (H : Hashes m) (C : Cells m) (k : Seeds),
      (forsSign H C k p indices >>= fun _ => rest) =
        ((·.1) <$> forsSign H C k p indices) >>= fun _ => rest := by
    intro H C k
    simp only [bind_map_left]
  rw [e, e, forsSign_fst_congr hH hS hleaf hsecret]

/-! ## One-time signatures -/

/-- **A one-time signature over cells reads the chains at steps up to `chainSteps`.** -/
theorem otsSign_clamp (H : Hashes m) (C : Cells m) (k : Seeds) (p : Position) (V : Node) :
    otsSign H C k p V = (do
      let some (counter, digits) ← otsCounter H k.S p V | return none
      let values ← Vector.ofFnM fun i : Fin 53 => C.chainValue p i (clamp digits)[i]
      return some (counter, values)) := by
  unfold otsSign
  conv_lhs => rw [← otsCounter_clamp]
  simp only [bind_map_left]
  refine bind_congr fun r => ?_
  rcases r with _ | ⟨counter, digits⟩ <;> rfl

/-- A one-time signature over cells depends on the cells only through the chain values at steps
up to `chainSteps`. -/
theorem otsSign_congr (hH : PubSim H H' k.S k.skPrf) (hS : k'.S = k.S)
    (hchain : ∀ p i t, t ≤ chainSteps → C'.chainValue p i t = C.chainValue p i t)
    (p : Position) (V : Node) :
    otsSign H' C' k' p V = otsSign H C k p V := by
  have hf : ∀ d : Vector ℕ 53, (fun i : Fin 53 => C'.chainValue p i (clamp d)[i]) =
      fun i : Fin 53 => C.chainValue p i (clamp d)[i] :=
    fun d => funext fun i => hchain p i _ (clamp_getElem_le d i)
  simp only [otsSign_clamp, hS, hH.otsCounter_eq, hf]

/-- One layer of a signature over cells depends on the cells only through the chain values at
steps up to `chainSteps`. -/
theorem xmssSign_congr (hH : PubSim H H' k.S k.skPrf) (hmode : k'.mode = k.mode)
    (hS : k'.S = k.S) (hprf : k'.skPrf = k.skPrf)
    (hchain : ∀ p i t, t ≤ chainSteps → C'.chainValue p i t = C.chainValue p i t)
    (p : Position) (V : Node) :
    xmssSign H' C' k' p V = xmssSign H C k p V := by
  simp only [xmssSign, otsSign_congr hH hS hchain,
    xmssTree_congr hH hmode hS hprf fun p i => hchain p i chainSteps (Nat.le_refl _)]

/-! ## The honest structure -/

/-- The node that a one-time key signs, over cells, depends on the cells only through the chain
ends, the FORS leaves and the effects of the reads of FORS secrets. -/
theorem signedNode_congr (hH : PubSim H H' k.S k.skPrf) (hmode : k'.mode = k.mode)
    (hS : k'.S = k.S) (hprf : k'.skPrf = k.skPrf)
    (hend : ∀ p i, C'.chainValue p i chainSteps = C.chainValue p i chainSteps)
    (hleaf : ∀ p x, C'.forsLeaf p x = C.forsLeaf p x)
    (hsecret : ∀ p x, (fun _ => ()) <$> C'.forsSecret p x = (fun _ => ()) <$> C.forsSecret p x)
    (p : Position) :
    signedNode H' C' k' p = signedNode H C k p := by
  unfold signedNode
  split <;> simp only [forsSign_fst_congr hH hS hleaf hsecret,
    xmssRoot_congr hH hmode hS hprf hend]

/-- The honest structure at a position, over cells, depends on the cells only through the chain
ends, the FORS leaves and the effects of the reads of FORS secrets. -/
theorem structureAt_congr (hH : PubSim H H' k.S k.skPrf) (hmode : k'.mode = k.mode)
    (hS : k'.S = k.S) (hprf : k'.skPrf = k.skPrf)
    (hend : ∀ p i, C'.chainValue p i chainSteps = C.chainValue p i chainSteps)
    (hleaf : ∀ p x, C'.forsLeaf p x = C.forsLeaf p x)
    (hsecret : ∀ p x, (fun _ => ()) <$> C'.forsSecret p x = (fun _ => ()) <$> C.forsSecret p x)
    (J : UInt32) :
    structureAt H' C' k' J = structureAt H C k J := by
  simp only [structureAt, hS, forsSign_bind_congr hH hS hleaf hsecret,
    xmssTree_congr hH hmode hS hprf hend, signedNode_congr hH hmode hS hprf hend hleaf hsecret,
    hH.otsCounter_eq]

/-- The honest structure over cells depends on the cells only through the chain ends, the FORS
leaves and the *effects* of the reads of FORS secrets: the values of the FORS secrets it reads
are dropped. -/
theorem structureOn_congr {H H' : Hashes m} {C C' : Cells m} {k k' : Seeds}
    (hH : PubSim H H' k.S k.skPrf) (hmode : k'.mode = k.mode) (hS : k'.S = k.S)
    (hprf : k'.skPrf = k.skPrf)
    (hend : ∀ p i, C'.chainValue p i chainSteps = C.chainValue p i chainSteps)
    (hleaf : ∀ p x, C'.forsLeaf p x = C.forsLeaf p x)
    (hsecret : ∀ p x, (fun _ => ()) <$> C'.forsSecret p x = (fun _ => ()) <$> C.forsSecret p x)
    (positions : List UInt32) :
    Cells.structureOn H' C' k' positions = Cells.structureOn H C k positions := by
  have hf : structureAt H' C' k' = structureAt H C k :=
    funext (structureAt_congr hH hmode hS hprf hend hleaf hsecret)
  simp only [structureOn, hf]

/-! ## Signing -/

variable {sk sk' : SecretKey}

omit [LawfulMonad m] in
/-- The randomizer candidates depend on the key only through mode, public seed, SK.prf and
root. -/
theorem randomizerCandidate_congr (hH : PubSim H H' sk.S sk.skPrf) (hmode : sk'.mode = sk.mode)
    (hS : sk'.S = sk.S) (hprf : sk'.skPrf = sk.skPrf) (hroot : sk'.root = sk.root) (M : Bytes) :
    randomizerCandidate H' sk' M = randomizerCandidate H sk M := by
  funext c
  simp only [randomizerCandidate, SecretKey.publicKey, hmode, hS, hprf, hroot, hH.randomizer,
    hH.messageDigest_eq]

omit [LawfulMonad m] in
/-- The randomizer search depends on the key only through mode, public seed, SK.prf and root. -/
theorem findRandomizer_congr (hH : PubSim H H' sk.S sk.skPrf) (hmode : sk'.mode = sk.mode)
    (hS : sk'.S = sk.S) (hprf : sk'.skPrf = sk.skPrf) (hroot : sk'.root = sk.root) (M : Bytes) :
    findRandomizer H' sk' M = findRandomizer H sk M := by
  simp only [findRandomizer, randomizerCandidate_congr hH hmode hS hprf hroot]

/-- Signing with its intermediate values, over cells, depends on the cells' chain values only at
steps up to `chainSteps`, and on the key only through mode, public seed, SK.prf and root. -/
theorem signDetail_congr (hH : PubSim H H' sk.S sk.skPrf) (hmode : sk'.mode = sk.mode)
    (hS : sk'.S = sk.S) (hprf : sk'.skPrf = sk.skPrf) (hroot : sk'.root = sk.root)
    (hchain : ∀ p i t, t ≤ chainSteps → C'.chainValue p i t = C.chainValue p i t)
    (hleaf : ∀ p x, C'.forsLeaf p x = C.forsLeaf p x)
    (hsec : ∀ p x, C'.forsSecret p x = C.forsSecret p x) (M : Bytes) :
    signDetail H' C' sk' M = signDetail H C sk M := by
  have hfors := forsSign_congr (k := sk.toSeeds) (k' := sk'.toSeeds) hH hS hleaf hsec
  have hxmss := xmssSign_congr (k := sk.toSeeds) (k' := sk'.toSeeds) hH hmode hS hprf hchain
  simp only [signDetail, findRandomizer_congr hH hmode hS hprf hroot, hfors, hxmss]

/-- Signing over cells depends on the cells' chain values only at steps up to `chainSteps`
(the digits of a digit hash are at most `chainSteps`), and on the key only through mode, public
seed, SK.prf and root. -/
theorem sign_congr {H H' : Hashes m} {C C' : Cells m} {sk sk' : SecretKey}
    (hH : PubSim H H' sk.S sk.skPrf) (hmode : sk'.mode = sk.mode) (hS : sk'.S = sk.S)
    (hprf : sk'.skPrf = sk.skPrf) (hroot : sk'.root = sk.root)
    (hchain : ∀ p i t, t ≤ chainSteps → C'.chainValue p i t = C.chainValue p i t)
    (hleaf : ∀ p x, C'.forsLeaf p x = C.forsLeaf p x)
    (hsec : ∀ p x, C'.forsSecret p x = C.forsSecret p x) (M : Bytes) :
    Cells.sign H' C' sk' M = Cells.sign H C sk M := by
  simp only [sign, signDetail_congr hH hmode hS hprf hroot hchain hleaf hsec]

end Cells

end Bonsai
