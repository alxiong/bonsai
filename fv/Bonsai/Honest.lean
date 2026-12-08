import Surface.Spec.KeyGen
import Surface.Spec.Sign
import Roadmap.L2
import Roadmap.L3
import Bonsai.L3P

/-!
# The honest structure

The values that an honest signer computes from its seeds, as functions of a position, for an
arbitrary hash family `H : Hashes Id`.

Plan: `fv/plans/proof-direct.md` (the game sequence: the events of the hops G3 to G4 compare a
forgery with these values); `fv/plans/lemmas.md` (extraction, OTS1).

The file has these parts.

1. The building blocks of the specification in the monad `Id` are the pure functions of the
   parametric lemmas: `Surface.Spec.chain` is `Roadmap.L2.chain`, `subtree` computes
   `Roadmap.L3.node`, `foldPath` is `Roadmap.L3.fold`, and `prunedSubtree` computes
   `Bonsai.L3P.spine`.
2. The honest structure (`Bonsai.Honest`): chain values, one-time public keys, tree nodes, FORS
   secrets and nodes, the node that a one-time key signs. Each is defined from the functions of
   the specification that key generation and signing use, with the recursion lemmas: a chain
   value is F of the value one step earlier, a tree node is H of its two children, the root that
   `xmssTree` returns is the node at the height of the tree.
3. Positions: the path of a position `J` through the three layers (`pathPos`), and the node that
   each one-time key on the path signs, which is the FORS public key or the root of the tree
   below (OTS1).
4. Counter searches: the counter that a search returns qualifies (OTS2, the part the extraction
   uses).
5. Bits and digits: digits are at most 7, FORS indices are below `2^10`, and a digit hash with a
   zero leading bit is determined by its 53 digits.

Every definition here is deterministic. There is no probability and no oracle.
-/

namespace Bonsai

open Surface.Spec Roadmap

/-! ## The building blocks of the specification as pure functions -/

/-- `Surface.Spec.chain` in the monad `Id` is the chain of L2 whose step `s` is F at the address
of step `s`. -/
theorem chain_run (H : Hashes Id) (S : Node) (p : Position) (i : ℕ) (X : Node) (a b : ℕ) :
    (chain H S p i X a b).run =
      L2.chain (fun s value => (H.F S (p.chainStep i s) value).run) X a b := by
  simp [chain, L2.chain, List.idRun_foldlM]

/-- The node that `Surface.Spec.subtree` returns in the monad `Id` is the node of the full tree,
whatever leaf the path is for. -/
theorem subtree_run_fst (leaf : ℕ → Id Node) (parent : ℕ → ℕ → Node → Node → Id Node)
    (x h i : ℕ) :
    (subtree leaf parent x h i).run.1 =
      L3.node (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run) h i := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    simp only [subtree, L3.node, ← ih]
    rfl

/-- `Surface.Spec.foldPath` in the monad `Id` is the fold of L3. -/
theorem foldPath_run (parent : ℕ → ℕ → Node → Node → Id Node) (h i : ℕ) (x : Node)
    (path : List Node) :
    (foldPath parent h i x path).run =
      L3.fold (fun h i L R => (parent h i L R).run) h i x path := by
  induction path generalizing h i x with
  | nil => rfl
  | cons s rest ih =>
    simp only [foldPath, L3.fold_cons, L3.children]
    split <;> exact ih _ _ _

/-- The node that `Surface.Spec.prunedSubtree` returns in the monad `Id` is the leftmost node of
the pruned tree of L3P. -/
theorem prunedSubtree_run_fst (leaf : ℕ → Id Node) (parent : ℕ → ℕ → Node → Node → Id Node)
    (sibling : ℕ → Id Node) (built x h : ℕ) :
    (prunedSubtree leaf parent sibling built x h).run.1 =
      L3P.spine (fun i => (leaf i).run) (fun h i L R => (parent h i L R).run)
        (fun h => (sibling h).run) built h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [prunedSubtree, L3P.spine]
    split
    · exact subtree_run_fst leaf parent x (h + 1) 0
    · simp only [← ih]
      rfl

/-- The parent function of the tree of `p`: H at type 2, as a pure function. -/
def treeParentFn (H : Hashes Id) (S : Node) (p : Position) (h i : ℕ) (L R : Node) : Node :=
  (treeParent H S p h i L R).run

/-- The parent function of the FORS instance at `p`: H at type 3, as a pure function. -/
def forsParentFn (H : Hashes Id) (S : Node) (p : Position) (h i : ℕ) (L R : Node) : Node :=
  (forsParent H S p h i L R).run

/-- The step function of chain `i` of the one-time key at `p`: F at type 0, as a pure
function. -/
def chainStepFn (H : Hashes Id) (S : Node) (p : Position) (i s : ℕ) (X : Node) : Node :=
  (H.F S (p.chainStep i s) X).run

/-! ## The honest structure -/

namespace Honest

variable (H : Hashes Id) (k : Seeds)

/-- The honest value at step `s` of chain `i` of the one-time key at `p`. -/
def chainValue (p : Position) (i s : ℕ) : Node := (otsChainValue H k p i s).run

/-- The 53 honest chain ends of the one-time key at `p`. -/
def chainEnds (p : Position) : Vector Node 53 :=
  Vector.ofFn fun i : Fin 53 => chainValue H k p i chainSteps

/-- The honest public key of the one-time key at `p`, a leaf of the tree of `p`. -/
def otsLeaf (p : Position) : Node := (Surface.Spec.otsLeaf H k p).run

/-- The honest value at height `h` and index `i` of the tree of `p` (the layer and tree number of
`p`; the leaf of `p` is not used). The tree is the one `xmssTree` builds: for a custody key the
full tree over the one-time public keys, and for a regular key the built slice, the leftmost
nodes above it and the derived siblings (`Bonsai.L3P.prunedNode`). -/
def treeNode (p : Position) (h i : ℕ) : Node :=
  L3P.prunedNode (fun i => otsLeaf H k { p with leaf := i.toUInt32 }) (treeParentFn H k.S p)
    (fun h => (derivedSibling H k.S k.skPrf p h).run) (builtHeight k.mode p.layer) h i

/-- The honest root of the tree of `p`. -/
def treeRoot (p : Position) : Node := treeNode H k p (height p.layer) 0

/-- The node that the honest one-time key at `p` signs (OTS1). -/
def signedNode (p : Position) : Node := (Surface.Spec.signedNode H k p).run

/-- The result of the honest counter search of the one-time key at `p` for the node it signs: the
smallest qualifying counter with its digits, or `none` if the search is exhausted (OTS2). -/
def counter (p : Position) : Option (UInt32 × Vector ℕ 53) :=
  (otsCounter H k.S p (signedNode H k p)).run

/-- The honest FORS secret at absolute index `x` of the FORS instance at `p`. -/
def forsSecret (p : Position) (x : ℕ) : Node := (Surface.Spec.forsSecret H k p x).run

/-- The honest FORS leaf at absolute index `x` of the FORS instance at `p`. -/
def forsLeaf (p : Position) (x : ℕ) : Node :=
  (Surface.Spec.forsLeaf H k.S p x (forsSecret H k p x)).run

/-- The honest FORS node at height `h` and absolute index `i` of the FORS instance at `p`. -/
def forsNode (p : Position) (h i : ℕ) : Node :=
  L3.node (forsLeaf H k p) (forsParentFn H k.S p) h i

/-- The eighteen honest FORS roots of the FORS instance at `p`. -/
def forsRoots (p : Position) : Vector Node 18 :=
  Vector.ofFn fun t : Fin 18 => forsNode H k p forsHeight t

/-- The honest public key of the FORS instance at `p`. -/
def forsPk (p : Position) : Node := (forsPublicKey H k.S p (forsRoots H k p)).run

/-! ### Chains and one-time public keys -/

/-- An honest chain value is the chain of L2 from the secret of the chain. -/
theorem chainValue_eq (p : Position) (i s : ℕ) :
    chainValue H k p i s = L2.chain (chainStepFn H k.S p i) (otsSecret H k p i).run 0 s :=
  chain_run H k.S p i _ 0 s

/-- The honest value at step 0 is the secret of the chain. -/
theorem chainValue_zero (p : Position) (i : ℕ) :
    chainValue H k p i 0 = (otsSecret H k p i).run := by
  rw [chainValue_eq, L2.chain_self]

/-- The honest value at step `s + 1` is F, at the address of step `s`, of the value at
step `s`. -/
theorem chainValue_succ (p : Position) (i s : ℕ) :
    chainValue H k p i (s + 1) = (H.F k.S (p.chainStep i s) (chainValue H k p i s)).run := by
  rw [chainValue_eq, chainValue_eq, L2.chain_succ _ _ (Nat.zero_le s)]
  rfl

/-- The honest one-time public key is T, at type 1, of the honest chain ends. -/
theorem otsLeaf_eq (p : Position) :
    otsLeaf H k p = (H.T k.S p.otsPublicKey (chainEnds H k p).toArray).run := by
  simp only [otsLeaf, Surface.Spec.otsLeaf, Id.run_bind, Vector.idRun_ofFnM]
  rfl

/-! ### Trees -/

/-- The honest values of a tree do not depend on the leaf of the position that names it. -/
theorem treeNode_leaf (p : Position) (leaf : UInt32) :
    treeNode H k { p with leaf } = treeNode H k p := rfl

/-- The root that `xmssTree` returns is the honest root. -/
theorem xmssTree_run_fst (p : Position) : (xmssTree H k p).run.1 = treeRoot H k p := by
  rw [treeRoot, treeNode, L3P.prunedNode_zero]
  exact prunedSubtree_run_fst _ _ _ _ _ _

/-- `xmssRoot` is the honest root of the tree. -/
theorem xmssRoot_run (layer : Fin 3) (tree : UInt32) :
    (xmssRoot H k layer tree).run = treeRoot H k { layer, tree, leaf := 0 } :=
  xmssTree_run_fst H k { layer, tree, leaf := 0 }

/-- In the tree of a custody key, every node above the leaves is H, at type 2, of its two
children. -/
theorem treeNode_succ_of_custody (hmode : k.mode = .custody) (p : Position) {h i : ℕ}
    (hh : h < height p.layer) (hi : i < 2 ^ (height p.layer - (h + 1))) :
    treeNode H k p (h + 1) i =
      (H.H k.S (p.treeNode (h + 1) i) (treeNode H k p h (2 * i))
        (treeNode H k p h (2 * i + 1))).run := by
  have hb : builtHeight k.mode p.layer = height p.layer := by rw [hmode]; rfl
  exact L3P.isParent_slice _ _ _ _ (by rw [hb]; omega) (by rw [hb]; exact hi)

/-- In the tree of a custody key, the leaf with index `i` is the honest one-time public key at
that leaf. -/
theorem treeNode_zero_of_custody (hmode : k.mode = .custody) (p : Position) (i : ℕ) :
    treeNode H k p 0 i = otsLeaf H k { p with leaf := i.toUInt32 } := by
  have hb : builtHeight k.mode p.layer = height p.layer := by rw [hmode]; rfl
  rw [treeNode, L3P.prunedNode_of_le _ _ _ _ (Nat.zero_le _)]
  · rfl
  · right
    rw [hb]
    have : ∀ ℓ : Fin 3, 0 < height ℓ := by decide
    exact this p.layer

/-- On the path of a leaf in the built slice, in either mode, every node above the leaves is H,
at type 2, of its two children. Above the built slice the children are the leftmost node and the
derived sibling. -/
theorem treeNode_succ_of_live (p : Position) {idx : ℕ}
    (hidx : idx < 2 ^ builtHeight k.mode p.layer) (j : ℕ) :
    treeNode H k p (j + 1) (idx / 2 ^ (j + 1)) =
      (H.H k.S (p.treeNode (j + 1) (idx / 2 ^ (j + 1)))
        (treeNode H k p j (2 * (idx / 2 ^ (j + 1))))
        (treeNode H k p j (2 * (idx / 2 ^ (j + 1)) + 1))).run :=
  L3P.isParent_of_lt _ _ _ _ hidx j

/-- From the built height of the tree, the honest value at index 1 is the derived sibling. -/
theorem treeNode_one_of_le (p : Position) {h : ℕ} (hh : builtHeight k.mode p.layer ≤ h) :
    treeNode H k p h 1 = (derivedSibling H k.S k.skPrf p h).run :=
  L3P.prunedNode_sibling _ _ _ _ hh (by decide)

/-! ### FORS -/

/-- An honest FORS leaf is F, at type 3 and height 0, of the honest secret. -/
theorem forsNode_zero (p : Position) (x : ℕ) :
    forsNode H k p 0 x = (H.F k.S (p.forsNode 0 x) (forsSecret H k p x)).run := rfl

/-- An honest FORS node above the leaves is H, at type 3, of its two children. -/
theorem forsNode_succ (p : Position) (h i : ℕ) :
    forsNode H k p (h + 1) i =
      (H.H k.S (p.forsNode (h + 1) i) (forsNode H k p h (2 * i))
        (forsNode H k p h (2 * i + 1))).run := rfl

/-- The root that `forsTree` returns for tree `t` is the honest node at height 10 and
index `t`. -/
theorem forsTree_run_fst (p : Position) (t index : ℕ) :
    (forsTree H k p t index).run.1 = forsNode H k p forsHeight t :=
  subtree_run_fst _ _ _ _ _

/-- The public key that `forsSign` returns is the honest FORS public key, whatever the
indices. -/
theorem forsSign_run_fst (p : Position) (indices : Vector ℕ 18) :
    (forsSign H k p indices).run.1 = forsPk H k p := by
  simp only [forsSign, Id.run_bind, Vector.idRun_ofFnM, forsPk, forsRoots, Id.run_pure,
    Vector.map_ofFn, Function.comp_def, forsTree_run_fst]

end Honest

/-! ## Positions -/

/-- The positions on the path of the hypertree position `J`: the leaf of the bottom tree, then at
each layer the leaf that signs the tree below, as verification computes them. -/
def pathPos (J : UInt32) : Fin 3 → Position
  | 0 => position 0 J
  | 1 => position 1 (position 0 J).tree
  | 2 => position 2 (position 1 (position 0 J).tree).tree

/-- The position of the path in layer `ℓ` is in layer `ℓ`. -/
@[simp]
theorem pathPos_layer (J : UInt32) : ∀ ℓ : Fin 3, (pathPos J ℓ).layer = ℓ
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

/-- A number is its high part shifted back, or-ed with its low `n` bits. -/
theorem nat_split (t n : ℕ) : (t >>> n) <<< n ||| t % 2 ^ n = t := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (Nat.two_pow_pos n)), Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, Nat.div_add_mod']

/-- The leaf of a position is below the height of its layer. -/
theorem position_leaf_lt (t : UInt32) :
    ∀ ℓ : Fin 3, (position ℓ t).leaf.toNat < 2 ^ height ℓ
  | 0 => by
    show (t % 256).toNat < 2 ^ 8
    rw [UInt32.toNat_mod]
    exact Nat.mod_lt _ (by decide)
  | 1 => by
    show (t % 256).toNat < 2 ^ 8
    rw [UInt32.toNat_mod]
    exact Nat.mod_lt _ (by decide)
  | 2 => by
    show (t % 65536).toNat < 2 ^ 16
    rw [UInt32.toNat_mod]
    exact Nat.mod_lt _ (by decide)

/-- The leaf of every position on a path is below the height of its layer. -/
theorem pathPos_leaf_lt (J : UInt32) :
    ∀ ℓ : Fin 3, (pathPos J ℓ).leaf.toNat < 2 ^ height (pathPos J ℓ).layer
  | 0 => position_leaf_lt _ 0
  | 1 => position_leaf_lt _ 1
  | 2 => position_leaf_lt _ 2

/-- Layer 1: the tree number below a position, `tree · 2^8 + leaf`, is the index that the
position was split from. -/
theorem position_one_tree (t : UInt32) :
    (position 1 t).tree <<< (height 1).toUInt32 ||| (position 1 t).leaf = t := by
  show (t >>> 8) <<< 8 ||| t % 256 = t
  apply UInt32.toNat_inj.mp
  have ht := t.toNat_lt
  have h8 : (8 : UInt32).toNat % 32 = 8 := by decide
  have h256 : (256 : UInt32).toNat = 2 ^ 8 := by decide
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight, UInt32.toNat_mod, h8,
    h256, Nat.mod_eq_of_lt, nat_split]
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := Nat.div_mul_le_self t.toNat (2 ^ 8)
  omega

/-- Layer 2: the tree number below a position, `tree · 2^16 + leaf`, is the index that the
position was split from. -/
theorem position_two_tree (t : UInt32) :
    (position 2 t).tree <<< (height 2).toUInt32 ||| (position 2 t).leaf = t := by
  show (t >>> 16) <<< 16 ||| t % 65536 = t
  apply UInt32.toNat_inj.mp
  have ht := t.toNat_lt
  have h16 : (16 : UInt32).toNat % 32 = 16 := by decide
  have h65536 : (65536 : UInt32).toNat = 2 ^ 16 := by decide
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight, UInt32.toNat_mod, h16,
    h65536, Nat.mod_eq_of_lt, nat_split]
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := Nat.div_mul_le_self t.toNat (2 ^ 16)
  omega

/-- The top position on every path is in tree 0 of layer 2. -/
theorem pathPos_two_tree (J : UInt32) : (pathPos J 2).tree = 0 := by
  show J >>> 8 >>> 8 >>> 16 = 0
  apply UInt32.toNat_inj.mp
  have hJ := J.toNat_lt
  have h8 : (8 : UInt32).toNat % 32 = 8 := by decide
  have h16 : (16 : UInt32).toNat % 32 = 16 := by decide
  rw [UInt32.toNat_shiftRight, UInt32.toNat_shiftRight, UInt32.toNat_shiftRight, h8, h16,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  show J.toNat / 2 ^ 8 / 2 ^ 8 / 2 ^ 16 = 0
  omega

/-! ## The node that a one-time key signs -/

namespace Honest

variable (H : Hashes Id) (k : Seeds)

/-- At layer 0 the one-time key signs the honest public key of the FORS instance at its
position. -/
theorem signedNode_pathPos_zero (J : UInt32) :
    signedNode H k (pathPos J 0) = forsPk H k (pathPos J 0) :=
  forsSign_run_fst H k (pathPos J 0) _

/-- At layer 1 the one-time key on the path of `J` signs the honest root of the layer-0 tree on
that path. -/
theorem signedNode_pathPos_one (J : UInt32) :
    signedNode H k (pathPos J 1) = treeRoot H k (pathPos J 0) := by
  show (xmssRoot H k 0 ((position 1 (position 0 J).tree).tree <<< (height 1).toUInt32 |||
    (position 1 (position 0 J).tree).leaf)).run = _
  rw [position_one_tree, xmssRoot_run]
  rfl

/-- At layer 2 the one-time key on the path of `J` signs the honest root of the layer-1 tree on
that path. -/
theorem signedNode_pathPos_two (J : UInt32) :
    signedNode H k (pathPos J 2) = treeRoot H k (pathPos J 1) := by
  show (xmssRoot H k 1 ((position 2 (position 1 (position 0 J).tree).tree).tree <<<
    (height 2).toUInt32 ||| (position 2 (position 1 (position 0 J).tree).tree).leaf)).run = _
  rw [position_two_tree, xmssRoot_run]
  rfl

/-- The honest root of the layer-2 tree on every path is `PK.root` as key generation computes
it. -/
theorem treeRoot_pathPos_two (J : UInt32) :
    treeRoot H k (pathPos J 2) = (xmssRoot H k 2 0).run := by
  rw [xmssRoot_run]
  show treeNode H k (pathPos J 2) (height 2) 0 = treeNode H k { layer := 2, tree := 0, leaf := 0 }
    (height 2) 0
  have h : pathPos J 2 = { layer := 2, tree := 0, leaf := (pathPos J 2).leaf } := by
    rw [← pathPos_two_tree J]
    rfl
  rw [h]
  rfl

end Honest

/-! ## Counter searches -/

/-- A counter that a search returns passes the attempt, with the result returned. -/
theorem searchFrom_run_some {α : Type} (attempt : UInt32 → Id (Option α)) (fuel : ℕ)
    (start c : UInt32) (result : α)
    (h : (searchFrom attempt fuel start).run = some (c, result)) :
    (attempt c).run = some result := by
  induction fuel generalizing start with
  | zero => simp [searchFrom] at h
  | succ fuel ih =>
    simp only [searchFrom, Id.run_bind] at h
    cases hstart : (attempt start).run with
    | none =>
      rw [hstart] at h
      exact ih _ h
    | some r =>
      rw [hstart] at h
      simp only [Id.run_pure, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, hstart, h.2]

/-- The counter and digits that the honest search returns: the digit hash of that counter
qualifies and has those digits. -/
theorem otsCounter_run_some (H : Hashes Id) (S : Node) (p : Position) (V : Node) (c : UInt32)
    (d : Vector ℕ 53) (h : (otsCounter H S p V).run = some (c, d)) :
    qualifies (digitHash H S p V c).run = true ∧ d = digits (digitHash H S p V c).run := by
  have h' := searchFrom_run_some _ _ _ _ _ h
  simp only [otsAttempt, Id.run_bind, Id.run_pure] at h'
  split at h'
  · rename_i hq
    exact ⟨hq, by simpa using h'.symm⟩
  · simp at h'

/-! ## Bits and digits -/

/-- Reading bits most significant first from the value `v`: the result is below
`2^length · (v + 1)`. -/
theorem foldl_bits_lt (b : ℕ → ℕ) (hb : ∀ i, b i < 2) (l : List ℕ) (v : ℕ) :
    l.foldl (fun value i => 2 * value + b i) v < 2 ^ l.length * (v + 1) := by
  induction l generalizing v with
  | nil => simp
  | cons a l ih =>
    have h := ih (2 * v + b a)
    have hb' := hb a
    calc (a :: l).foldl (fun value i => 2 * value + b i) v
        < 2 ^ l.length * (2 * v + b a + 1) := h
      _ ≤ 2 ^ l.length * (2 * (v + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ (a :: l).length * (v + 1) := by
        rw [List.length_cons, Nat.pow_succ, Nat.mul_assoc]

/-- A bit is 0 or 1. -/
theorem bit_lt (data : Bytes) (i : ℕ) : bit data i < 2 := Nat.mod_lt _ (by decide)

/-- A number read from `count` bits is below `2^count`. -/
theorem bits_lt (data : Bytes) (start count : ℕ) : bits data start count < 2 ^ count := by
  have h := foldl_bits_lt (fun i => bit data (start + i)) (fun i => bit_lt data _)
    (List.range count) 0
  simpa [bits] using h

/-- Every FORS index is below `2^10`. -/
theorem forsIndices_lt (D : Vector UInt8 64) (t : Fin 18) :
    (forsIndices D)[t] < 2 ^ forsHeight := by
  simp only [forsIndices, Fin.getElem_fin, Vector.getElem_ofFn]
  exact bits_lt _ _ _

/-- Every digit is at most 7. -/
theorem digit_le (G : Node) (i : ℕ) : digit G i ≤ chainSteps := by
  have := bits_lt G.toArray (leadingZeroBits + digitBits * i) digitBits
  simp only [digit]
  show _ ≤ 7
  have h8 : 2 ^ digitBits = 8 := by decide
  omega

/-- Entry `i` of the digit vector is digit `i`. -/
theorem digits_getElem (G : Node) (i : Fin 53) : (digits G)[i] = digit G i := by
  simp [digits]

/-- Digit `i` in terms of its three bits, the bits `1 + 3i`, `2 + 3i` and `3 + 3i` of the
node. -/
theorem digit_eq_bits (G : Node) (i : ℕ) :
    digit G i = 4 * bit G.toArray (1 + 3 * i) + 2 * bit G.toArray (1 + 3 * i + 1) +
      bit G.toArray (1 + 3 * i + 2) := by
  show bits G.toArray (1 + 3 * i) 3 = _
  simp only [bits, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.foldl_cons, List.foldl_nil, Nat.add_zero]
  omega

/-- A byte is determined by its eight bits. -/
theorem byte_eq_of_bits (x y : UInt8)
    (h : ∀ b, b < 8 → x.toNat / 2 ^ (7 - b) % 2 = y.toNat / 2 ^ (7 - b) % 2) : x = y := by
  apply UInt8.toNat_inj.mp
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  simp only [Nat.reduceSub, Nat.reducePow] at h0 h1 h2 h3 h4 h5 h6 h7
  omega

/-- Bit `8j + b` of a node is bit `b` of its byte `j`, most significant first. -/
theorem bit_node (G : Node) (j b : ℕ) (hj : j < 20) (hb : b < 8) :
    bit G.toArray (8 * j + b) = G[j].toNat / 2 ^ (7 - b) % 2 := by
  have h1 : (8 * j + b) / 8 = j := by omega
  have h2 : (8 * j + b) % 8 = b := by omega
  simp [bit, h1, h2, hj]

/-- A node is determined by its 160 bits. -/
theorem node_eq_of_bits (G G' : Node) (h : ∀ n, n < 160 → bit G.toArray n = bit G'.toArray n) :
    G = G' := by
  ext j hj
  apply byte_eq_of_bits
  intro b hb
  rw [← bit_node G j b hj hb, ← bit_node G' j b hj hb]
  exact h _ (by omega)

/-- Two digit hashes with a zero leading bit and the same 53 digits are equal: the leading bit
and the digits are all 160 bits of a node. -/
theorem eq_of_digits_eq (G G' : Node) (hG : leadingBitZero G = true)
    (hG' : leadingBitZero G' = true) (hd : digits G = digits G') : G = G' := by
  apply node_eq_of_bits
  intro n hn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have e : ∀ X : Node, leadingBitZero X = true → bit X.toArray 0 = 0 := by
      intro X hX
      simpa [leadingBitZero, bits, List.range_succ] using hX
    rw [h0, e G hG, e G' hG']
  · have hi : (n - 1) / 3 < 53 := by omega
    have hdi : digit G ((n - 1) / 3) = digit G' ((n - 1) / 3) := by
      have := congrArg (fun v : Vector ℕ 53 => v[(⟨(n - 1) / 3, hi⟩ : Fin 53)]) hd
      simpa [digits] using this
    rw [digit_eq_bits, digit_eq_bits] at hdi
    have a1 := bit_lt G.toArray (1 + 3 * ((n - 1) / 3))
    have a2 := bit_lt G.toArray (1 + 3 * ((n - 1) / 3) + 1)
    have a3 := bit_lt G.toArray (1 + 3 * ((n - 1) / 3) + 2)
    have b1 := bit_lt G'.toArray (1 + 3 * ((n - 1) / 3))
    have b2 := bit_lt G'.toArray (1 + 3 * ((n - 1) / 3) + 1)
    have b3 := bit_lt G'.toArray (1 + 3 * ((n - 1) / 3) + 2)
    have hcases : n = 1 + 3 * ((n - 1) / 3) ∨ n = 1 + 3 * ((n - 1) / 3) + 1 ∨
        n = 1 + 3 * ((n - 1) / 3) + 2 := by omega
    rcases hcases with hn | hn | hn <;> rw [hn] <;> omega

end Bonsai
