import Obs

/-!
# 3. A model, and how to swap the baseline semantics

The axioms are not vacuous: `Obs` builds every class from a semantics of *observations*.
Commands are lower sets of flagged observations; `⨾` is concatenation, `⋒` a weak meet, and `∥`
a convolution over a span of agent labels. The only thing a semantics supplies is the
observations and a few properties of them (`Obs.IndexedObs`, `Obs.StepObs`,
`Obs.CompleteSteps`): concatenation, prefixes, relabelling along maps of states and labels.
Runs, finite or infinite, are one instance (`Obs.Run`); another baseline (say, pairs of
endpoints, or traces with richer labels) needs only those properties, and then inherits every
law of the algebra, the state maps, and everything built on them.
-/

namespace Showcase.Model

open Obs RGAlgebra

variable (S : Type)

/-- Commands over runs form a rely-guarantee algebra with tests and steps. -/
noncomputable example : RelyGuaranteeAlgebra (Cmd (Flagged.fails (Runs S Agent))) :=
  inferInstance

noncomputable example : SyncSteps (Cmd (Flagged.fails (Runs S Agent))) S := inferInstance

/-- They are related along maps of states: pulling back and pushing forward along projections,
and restricting to and extending from subsets. Data refinement uses both. -/
noncomputable example : StateMaps (fun σ => Cmd (Flagged.fails (Runs σ Agent))) := inferInstance

noncomputable example : SubsetMaps (fun σ => Cmd (Flagged.fails (Runs σ Agent))) := inferInstance

/-- The model separates total from partial correctness: running forever does not terminate. -/
example [Nonempty S] :
    (terminate (α := S) : Cmd (Flagged.fails (Runs S Agent))) < RelyGuaranteeAlgebra.chaos :=
  Run.terminate_lt_chaos

/-! What a new baseline semantics has to provide: -/

#check @Obs.IndexedObs
#check @Obs.StepObs
#check @Obs.CompleteSteps

end Showcase.Model
