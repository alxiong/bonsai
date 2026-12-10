import Surface.Spec.Digest
import Surface.Spec.Wots
import Surface.Spec.Merkle
import Surface.Spec.Signature

/-!
# Verification

`verify`, the target of the refinement theorem `verify_refines`.

Plan: `fv/plans/rust-refinement.md`; spec section 6.

`verify` takes the public key, the message and the signature as byte strings and is total: it
returns `false` on every input that is not a valid signature. `verifySignature` is steps 2 to 5
on the decoded fields.
-/

namespace Surface.Spec

variable {m : Type → Type} [Monad m]

/-! ## FORS (spec section 6, step 3) -/

/-- The FORS leaf at absolute index `x` of the FORS instance at `p`: F of its secret at type 3,
height 0. -/
def forsLeaf (H : Hashes m) (S : Node) (p : Position) (x : Nat) (secret : Node) : m Node :=
  H.F S (p.forsNode 0 x) secret

/-- The FORS parent at height `h` and absolute index `i`: H at type 3. -/
def forsParent (H : Hashes m) (S : Node) (p : Position) (h i : Nat) (L R : Node) : m Node :=
  H.H S (p.forsNode h i) L R

/-- The public key of the FORS instance at `p`, from its eighteen roots in order: T at type 4. -/
def forsPublicKey (H : Hashes m) (S : Node) (p : Position) (roots : Vector Node forsTrees) :
    m Node :=
  H.T S p.forsRoots roots.toArray

/-- The root of FORS tree `t` recovered from a proof for index `index`. The secret is the leaf
with absolute index `1024·t + index`. -/
def forsRootFromProof (H : Hashes m) (S : Node) (p : Position) (t index : Nat)
    (proof : ForsProof) : m Node := do
  let x := 2 ^ forsHeight * t + index
  let leaf ← forsLeaf H S p x proof.secret
  rootFromPath (forsParent H S p) 0 x leaf proof.path.toList

/-- The FORS public key recovered from the eighteen proofs of a signature. -/
def forsPublicKeyFromSig (H : Hashes m) (S : Node) (p : Position) (indices : ForsIndices)
    (proofs : Vector ForsProof forsTrees) : m Node := do
  let roots ← Vector.ofFnM fun t : Fin forsTrees => forsRootFromProof H S p t indices[t] proofs[t]
  forsPublicKey H S p roots

/-! ## XMSS (spec section 6, step 4) -/

/-- The hypertree parent at height `h` and index `i` of the tree of `p`: H at type 2. -/
def treeParent (H : Hashes m) (S : Node) (p : Position) (h i : Nat) (L R : Node) : m Node :=
  H.H S (p.treeNode h i) L R

/-- The public key of the one-time key at `p` recovered from a counter and 53 chain values that
sign the node `V`, or `none` unless the leading bit of G is zero and the digits sum to 232. Each
chain value advances from its digit through step 7. -/
def otsPublicKeyFromSig (H : Hashes m) (S : Node) (p : Position) (V : Node) (counter : UInt32)
    (values : Vector Node chains) : m (Option Node) := do
  let G ← digitHash H S p V counter
  if qualifies G then
    let ends ← Vector.ofFnM fun i : Fin chains => chain H S p i values[i] (digit G i) chainSteps
    some <$> otsPublicKey H S p ends
  else
    return none

/-- The root of the tree of `p` recovered from one layer of a signature over the node `V`, or
`none` if the one-time signature is rejected. The authentication path folds into the one-time
public key with H at type 2. -/
def xmssRootFromSig (H : Hashes m) (S : Node) (p : Position) (V : Node)
    (layer : XmssSig (height p.layer)) : m (Option Node) := do
  let some leaf ← otsPublicKeyFromSig H S p V layer.counter layer.chains | return none
  some <$> rootFromPath (treeParent H S p) 0 p.leaf.toNat leaf layer.path.toList

/-! ## Verification (spec section 6) -/

/-- Steps 2 to 5: whether `sig` is a valid signature of the message `M` under `pk`. Each layer
passes its root and its tree number to the next layer, and the root of layer 2 must equal
`PK.root`. -/
def verifySignature (H : Hashes m) (pk : PublicKey) (M : Bytes) (sig : Signature) : m Bool := do
  let D ← messageDigest H sig.R pk M
  let p0 := position 0 (positionJ D)
  let V0 ← forsPublicKeyFromSig H pk.S p0 (forsIndices D) sig.fors
  let some V1 ← xmssRootFromSig H pk.S p0 V0 sig.layer0 | return false
  let p1 := position 1 p0.tree
  let some V2 ← xmssRootFromSig H pk.S p1 V1 sig.layer1 | return false
  let p2 := position 2 p1.tree
  let some V3 ← xmssRootFromSig H pk.S p2 V2 sig.layer2 | return false
  return V3 == pk.root

/-- Whether `sig` is a valid signature of the exact message bytes `M` under the public key `pk`.
Step 1: a public key of other than 40 bytes or a signature of other than 7,812 bytes is
rejected. -/
def verify (H : Hashes m) (pk M sig : Bytes) : m Bool :=
  match PublicKey.decode pk, Signature.decode sig with
  | some pk, some sig => verifySignature H pk M sig
  | _, _ => pure false

end Surface.Spec
