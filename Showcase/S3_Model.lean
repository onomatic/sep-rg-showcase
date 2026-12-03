import Obs

/-!
# 3. A model of the algebra, from a small base

## The problem

The algebra of section 2 is large. The classes the rest of the development uses ask for
**80 laws**, beyond those of a completely distributive lattice:

| class | laws |
| --- | --- |
| `SeqAlgebra`, `RelyGuaranteeAlgebra` | 20 |
| `SeqTests`, `Tests` | 5 |
| `Steps`, `SyncSteps`, `AtomicSteps`, `InfiniteSync` | 27 |
| `StateMaps` (along onto maps of states, used by data refinement) | 18 |
| `SubsetMaps` (along inclusions of subsets) | 10 |

Checking these directly for a semantics, say traces, means one long proof per law, each
re-deriving the same facts about traces, and redoing all of it for the next semantics (with
different steps, or labels, or endpoints only).

## The construction

Start from something much simpler, and lift.

1. **Observations form a category** (`Obs.SeqObs`): each has a source, a target, units, and
   concatenation where one ends and the next begins. An observation may have *no* target: an
   infinite run is a long arrow, which nothing follows. Observations are ordered by prefix.
2. **Flag each observation** with how it ends (`Obs.Flagged`): it terminated, it failed (was cut
   short), or it aborted. A failed observation is below its extensions, an aborted one above
   them.
3. **Commands are lower sets** of flagged observations, containing the immediate failures
   (`Obs.Cmd`). Lower sets of a preorder form a completely distributive lattice for free: choice
   is union, `⊤` is abort, `⊥` is magic.
4. **Operations are convolutions.** `⨾` is the convolution of concatenation. Weak conjunction is
   a weak meet, from the order relating an abort to the runs through it. Parallel composition is
   a convolution over a **span** of relabellings, `c ∥ d = ∃_merge (fst* c ⋒ snd* d)`: pull each
   thread back to observations of a pair, conjoin, push forward along the merge. A span
   generalises convolution: weak conjunction is the identity span, and separating conjunction is
   the same construction over a span of states rather than of labels.
5. **Maps between state types** are pulling back and pushing forward along maps of observations,
   so `StateMaps` and `SubsetMaps` come from the same functoriality.

## The result

Every law is proved once, generically, from properties of the observations. A semantics
provides **30 laws** instead of 80, each a simple fact about its observations:

| class | laws | what it says |
| --- | --- | --- |
| `SeqObs` | 7 | a category, with infinite observations having no target |
| `IndexedObs` | 14 | relabelling states and labels is a functor (4), functorial (3), lifts prefixes and continuations (2), preserves weak pullbacks (1); prefixes are linear, concatenation cancels on the left, a unit has no proper prefix, only units map to units (4) |
| `StepObs` | 6 | an observation is a unit or a step followed by an observation |
| `CompleteSteps` | 3 | observations are determined by, and are limits of, their finite prefixes |

Runs, finite or infinite, are one instance (`Obs.Run`). Another baseline semantics, with other
kinds of observations, labels or steps, provides these 30 and inherits the whole algebra.
-/

namespace Showcase.Model

open Obs RGAlgebra

/-! ### The pieces, as defined -/

section Generic

variable {O P : Type*} [SeqObs O P]

/-- Sequential composition is the convolution of concatenation. -/
example (c d : Cmd (Flagged.fails P)) (x : Flagged P) :
    x ∈ (Cmd.seq c d).carrier ↔ ∃ a ∈ c.carrier, ∃ b ∈ d.carrier, x ≤ Flagged.sq a b :=
  Cmd.mem_seq

/-- Commands over any category of observations are a completely distributive lattice with
sequential composition. -/
noncomputable example : SeqAlgebra (Cmd (Flagged.fails P)) := inferInstance

end Generic

variable (S : Type)

/-- Parallel composition over runs is the convolution over the span of agents. -/
example (c d : Cmd (Flagged.fails (Runs S Agent))) :
    RelyGuaranteeAlgebra.par c d =
      Cmd.push (Indexed.span (Runs S)).merge
        (Cmd.conj (Cmd.pull (Indexed.span (Runs S)).fst c)
          (Cmd.pull (Indexed.span (Runs S)).snd d)) :=
  rfl

/-! ### Runs inherit everything -/

noncomputable example : RelyGuaranteeAlgebra (Cmd (Flagged.fails (Runs S Agent))) :=
  inferInstance

noncomputable example : SyncSteps (Cmd (Flagged.fails (Runs S Agent))) S := inferInstance

noncomputable example : StateMaps (fun σ => Cmd (Flagged.fails (Runs σ Agent))) := inferInstance

noncomputable example : SubsetMaps (fun σ => Cmd (Flagged.fails (Runs σ Agent))) := inferInstance

/-- The model is not degenerate: it separates total from partial correctness, since running
forever does not terminate. -/
example [Nonempty S] :
    (terminate (α := S) : Cmd (Flagged.fails (Runs S Agent))) < RelyGuaranteeAlgebra.chaos :=
  Run.terminate_lt_chaos

end Showcase.Model
