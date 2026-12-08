import Extracted.Funs
import Refinement.Bytes

/-!
# Refinement of the verifier

Plan: `fv/plans/rust-refinement.md`, milestone V.

`zpq_blake2_160.verify.verify` is the Lean model of the Rust verifier `src/verify.rs`, generated
by Aeneas (`Extracted/Funs.lean`). Its type is

```lean
zpq_blake2_160.verify.verify (public_key message signature : Aeneas.Std.Slice Aeneas.Std.U8) :
  Aeneas.Std.Result Bool
```

The target theorem is `verify_refines`: for every public key `pk`, message `m` and signature
`sig`,

```lean
zpq_blake2_160.verify.verify pk m sig =
  .ok (Surface.Spec.Concrete.verify (Bytes.ofSlice pk) (Bytes.ofSlice m) (Bytes.ofSlice sig))
```

The equation says that the Rust verifier returns the specification's verdict on every input, and
that it never panics, overflows or diverges. It is proven with one `@[step]` lemma per extracted
function, bottom up from `hash.bits` and `hash.Position.address` to `verify.verify_sized`. The
BLAKE2 calls are the definitions of `Extracted/FunsExternal.lean`, which are the
`Surface.Blake2` functions; their incremental form is the RFC 7693 property ENC3.
-/
