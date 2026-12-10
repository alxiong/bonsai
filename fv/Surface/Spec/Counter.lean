/-!
# Counter search

The search for the smallest counter that an attempt accepts.

Plan: `fv/plans/lemmas.md` (OTS2); spec section 5 (steps 1 and 3).

Signing searches the counters 0 to 2^32 − 1 in order twice: for the randomizer (step 1,
`findRandomizer` in `Sign.lean`) and for the counter of each one-time signature (step 3,
`otsCounter` in `Wots.lean`). Both are `smallestCounter` with an attempt of their own. The search
names no hash: `attempt c` says whether the counter `c` is accepted and, if so, with what result.
An exhausted search gives `none`.
-/

namespace Surface.Spec

variable {m : Type → Type} [Monad m]

/-- The first counter among `c, c + 1, …` for which `attempt` gives a result, trying at most
`fuel` counters. -/
def searchFrom {α : Type} (attempt : UInt32 → m (Option α)) :
    (fuel : Nat) → (c : UInt32) → m (Option (UInt32 × α))
  | 0, _ => pure none
  | fuel + 1, c => do
    match ← attempt c with
    | some result => return some (c, result)
    | none => searchFrom attempt fuel (c + 1)

/-- The smallest counter from 0 to 2^32 − 1 for which `attempt` gives a result, with that result.
`none` if no counter does: the search is exhausted. -/
def smallestCounter {α : Type} (attempt : UInt32 → m (Option α)) : m (Option (UInt32 × α)) :=
  searchFrom attempt (2 ^ 32) 0

end Surface.Spec
