import Surface.Spec.Bytes

/-!
# Merkle trees

The two computations of a tree root: from all the leaves, together with the authentication path of
one leaf (the signer), and from one leaf and its authentication path (the verifier). FORS trees
and XMSS trees both use them.

Plan: spec section 3 (H: the left child first, and a node with an even index is a left child),
spec section 5 (steps 2 and 3), spec section 6 (steps 3 and 4).

Both functions take the hashes as arguments:

- `leaf i` is the leaf with index `i`;
- `parent h i L R` is the node at height `h` and index `i`, from its left child `L` and its right
  child `R`. The children of the node at height `h + 1` and index `i` are the nodes at height `h`
  with indices `2i` and `2i + 1`.
-/

namespace Surface.Spec

variable {m : Type → Type} [Monad m]

/-- The node at height `h` and index `i`, and the authentication path, lowest sibling first, of
the leaf below it selected by the low `h` bits of `x`: bit `j` of `x` says whether the path goes
through the right child at height `j`. The root does not depend on `x`. -/
def subtree (leaf : Nat → m Node) (parent : Nat → Nat → Node → Node → m Node) (x : Nat) :
    (h i : Nat) → m (Node × Vector Node h)
  | 0, i => do
    return (← leaf i, #v[])
  | h + 1, i => do
    let (left, pathLeft) ← subtree leaf parent x h (2 * i)
    let (right, pathRight) ← subtree leaf parent x h (2 * i + 1)
    let node ← parent (h + 1) i left right
    return (node, if x / 2 ^ h % 2 = 0 then pathLeft.push right else pathRight.push left)

/-- The node reached from `node` at height `height` and index `index` through the siblings
`path`, lowest first. At each step the low bit of the index orders the node and its sibling: a
node with an even index is the left child. The index then shifts right by one bit. -/
def foldPath (parent : Nat → Nat → Node → Node → m Node) :
    (height index : Nat) → (node : Node) → (path : List Node) → m Node
  | _, _, node, [] => pure node
  | height, index, node, sibling :: rest => do
    let above ←
      if index % 2 = 0 then parent (height + 1) (index / 2) node sibling
      else parent (height + 1) (index / 2) sibling node
    foldPath parent (height + 1) (index / 2) above rest

end Surface.Spec
