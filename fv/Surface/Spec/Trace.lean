import Surface.Spec.Verify

/-!
# Verification trace

Verification that also returns every oracle call, for extraction.

Plan: `fv/plans/lean-components.md` (extraction over traces).

The trace is produced by running `verify` itself with primitives that record each evaluation, so
it lists exactly the points that `verify` evaluates, in order, with their results.
-/

namespace Surface.Spec

variable {m : Type → Type} [Monad m]

/-- One evaluation of a primitive and its result. -/
structure Query where
  point : Point
  out : point.Out

/-- The primitives of `H` in a monad that also appends each evaluation to a log. -/
def Hashes.logging (H : Hashes m) : Hashes (StateT (Array Query) m) where
  blake2s input := do
    let out ← H.blake2s input
    modify (·.push ⟨.blake2s input, out⟩)
    return out
  blake2b input := do
    let out ← H.blake2b input
    modify (·.push ⟨.blake2b input, out⟩)
    return out
  blake2bKey40 key input := do
    let out ← H.blake2bKey40 key input
    modify (·.push ⟨.blake2bKey40 key input, out⟩)
    return out
  blake2bKey20 key input := do
    let out ← H.blake2bKey20 key input
    modify (·.push ⟨.blake2bKey20 key input, out⟩)
    return out

/-- `verify`, with every evaluation of a primitive that it made, in order. -/
def verifyTrace (H : Hashes m) (pk M sig : Bytes) : m (Bool × Array Query) :=
  (verify H.logging pk M sig).run #[]

end Surface.Spec
