import Surface.Spec.Bytes

/-!
# Merkle trees

The computations of a tree root: from all the leaves, together with the authentication path of
one leaf (the signer), and from one leaf and its authentication path (the verifier). FORS trees
and XMSS trees both use them.

- `subtree` is the signer's computation on a tree with all its leaves.
- `prunedSubtree` is the signer's computation on a tree of a regular key, which has only its
  leftmost leaves and takes the right siblings above them as given.
- `rootFromPath` is the verifier's computation.

Plan: spec section 3 (H: the left child first, and a node with an even index is a left child),
spec section 4 (item 3), spec section 5 (steps 2 and 3), spec section 6 (steps 3 and 4).

## Where the hashes come from

No function of this file names a hash. Each takes the tree's hashes as arguments:

- `leafAt i` is the leaf with index `i`;
- `hashParent h i L R` is the node at height `h` and index `i`, from its left child `L` and its
  right child `R`. The children of the node at height `h + 1` and index `i` are the nodes at
  height `h` with indices `2i` and `2i + 1`;
- `siblingAt h`, which only `prunedSubtree` takes, is the node at height `h` and index 1 of a
  tree whose leaves below that node are not built.

FORS and XMSS supply the same hash, `Hashes.H`, as `hashParent`, each with its own address, and
each has its own leaves:

- FORS: `hashParent` is `forsParent`, H at type 3 with words (hypertree leaf, `h`, `i`), and
  `leafAt i` is `forsLeaf` of the FORS secret at `i`, F at type 3 and height 0;
- XMSS: `hashParent` is `treeParent`, H at type 2 with words (0, `h`, `i`), and `leafAt i` is
  `otsLeaf`, the one-time public key at leaf `i`, T at type 1. `siblingAt` is `derivedSibling`,
  the sibling that a regular key derives from SK.prf.

The signer passes `leafAt` and `hashParent` to `subtree` (`forsTree`), and all three arguments to
`prunedSubtree` (`xmssTree`). The verifier has one leaf, so it passes only `hashParent`, to
`rootFromPath` (`forsRootFromProof`, `xmssRootFromSig`).

## The two computations on one tree

A tree of height 3 with its root at index 0. A node is written (height, index), and a leaf by its
index alone.

```
height 3                          (3,0)                  the root
                            /               \
height 2             (2,0)                     [2,1]
                    /      \                  /      \
height 1       [1,0]        (1,1)        (1,2)        (1,3)
               /   \        /   \        /   \        /   \
height 0      0     1     [2]   *3*     4     5      6     7
```

The leaf selected by `x = 3` is `*3*`. The nodes in parentheses above it are its ancestors, and
the nodes in brackets are its authentication path, lowest sibling first: leaf 2, node (1,0), node
(2,1).

- `subtree leafAt hashParent 3 3 0` computes all eight leaves with `leafAt` and all seven parents
  with `hashParent`, and returns the root (3,0) with that path.
- `rootFromPath hashParent 0 3 leaf path` starts from leaf 3 and its path, computes the three
  ancestors (1,1), (2,0) and (3,0) with `hashParent`, and returns the root.
-/

namespace Surface.Spec

variable {m : Type → Type} [Monad m]

/-- An authentication path of `n` nodes: the siblings of the ancestors of one leaf, lowest first,
that is, from the leaf to the root. -/
abbrev AuthPath (n : Nat) := Vector Node n

/-- The node at height `h` and index `i`, and the authentication path, lowest sibling first, of
the leaf below it selected by the low `h` bits of `x`: bit `j` of `x` says whether the path goes
through the right child at height `j`. The root does not depend on `x`.

```
                     node (h+1, i)  =  hashParent (h+1) i left right
                    /              \
       left (h, 2i)                 right (h, 2i+1)
      path of x below it            path of x below it
          pathLeft                      pathRight
```

Each recursive call returns its node and the path of the leaf that `x` selects below that node.
Bit `h` of `x` chooses the side of the selected leaf: if it is 0 the leaf is below `left`, and the
path is `pathLeft` followed by the sibling `right`; if it is 1 the leaf is below `right`, and the
path is `pathRight` followed by the sibling `left`. At height 0 the node is `leafAt i` and the
path is empty. -/
def subtree (leafAt : Nat → m Node) (hashParent : Nat → Nat → Node → Node → m Node) (x : Nat) :
    (h i : Nat) → m (Node × AuthPath h)
  | 0, i => do
    return (← leafAt i, #v[])
  | h + 1, i => do
    let (left, pathLeft) ← subtree leafAt hashParent x h (2 * i)
    let (right, pathRight) ← subtree leafAt hashParent x h (2 * i + 1)
    let node ← hashParent (h + 1) i left right
    return (node, if x / 2 ^ h % 2 = 0 then pathLeft.push right else pathRight.push left)

/-- The leftmost node at height `h` of a tree whose leaves are built only below the leftmost node
at height `built`, and the authentication path of the built leaf selected by `x`.

Up to height `built` this is `subtree`. At each height `h` from `built`, `siblingAt h` is the
right sibling, the node at height `h` and index 1, and `hashParent (h + 1) 0` combines the
accumulated left node with it (spec section 4, item 3). The path ends with these siblings. -/
def prunedSubtree (leafAt : Nat → m Node) (hashParent : Nat → Nat → Node → Node → m Node)
    (siblingAt : Nat → m Node) (built x : Nat) : (h : Nat) → m (Node × AuthPath h)
  | 0 => subtree leafAt hashParent x 0 0
  | h + 1 =>
    if h + 1 ≤ built then subtree leafAt hashParent x (h + 1) 0
    else do
      let (left, path) ← prunedSubtree leafAt hashParent siblingAt built x h
      let right ← siblingAt h
      let node ← hashParent (h + 1) 0 left right
      return (node, path.push right)

/-- The node reached from `node` at height `height` and index `index` through the siblings
`path`, lowest first. At each step the low bit of the index orders the node and its sibling: a
node with an even index is the left child. The index then shifts right by one bit.

From the leaf with index 5 (binary 101) and the path `[s0, s1, s2]`:

```
height 3            n3 = hashParent 3 0 s2 n2       index 1 is odd:  n2 is the right child
                   /    \
height 2         s2      n2 = hashParent 2 1 n1 s1  index 2 is even: n1 is the left child
                        /    \
height 1              n1      s1                    n1 = hashParent 1 2 s0 node
                     /    \                         index 5 is odd:  node is the right child
height 0           s0      node
```

The result is `n3`. From a leaf of a tree and the path that `subtree` returns for it, the result
is the root that `subtree` returns (`rootFromPath_subtree` in `Bonsai/SpecLemmas.lean`). -/
def rootFromPath (hashParent : Nat → Nat → Node → Node → m Node) :
    (height index : Nat) → (node : Node) → (path : List Node) → m Node
  | _, _, node, [] => pure node
  | height, index, node, sibling :: rest => do
    let above ←
      if index % 2 = 0 then hashParent (height + 1) (index / 2) node sibling
      else hashParent (height + 1) (index / 2) sibling node
    rootFromPath hashParent (height + 1) (index / 2) above rest

end Surface.Spec
