import Obs

/-!
# 3. A model of the algebra, from a small base

## The problem

The algebra of S2 is large. The classes the rest of the development uses, S2's algebra and the maps
between state types used by data refinement (S6), ask for **74 laws**, beyond those of a completely
distributive lattice (each a field of a class that is a proposition; counted below, by `lawCount`):

| class | laws |
| --- | --- |
| `SeqAlgebra`, `RelyGuaranteeAlgebra` | 20 |
| `SeqTests`, `Tests` | 5 |
| `Steps`, `SyncSteps`, `AtomicSteps`, `InfiniteSync` | 27 |
| `StateMaps` (along surjective maps of states, used by data refinement) | 15 |
| `SubsetMaps` (along inclusions of subsets) | 7 |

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
   (`Obs.Cmd`; `Flagged.fails P` names those failures). Lower sets of a preorder form a completely
   distributive lattice for free: choice is union, `⊤` is abort, `⊥` is magic.
4. **Operations are convolutions.** `⨾` is the convolution of concatenation. Weak conjunction is
   a weak meet, from the order relating an abort to the runs through it. Parallel composition is
   a convolution over a **span** of relabellings of who takes each step (each step of a run is
   labelled by an `Agent`: the program or the environment): `c ∥ d = ∃_merge (fst* c ⋒ snd* d)`.
   That is, pull each thread back along the relabelling from runs of the pair to runs of that
   thread (`fst*`, `snd*`), conjoin, and push forward along the relabelling that merges the two
   (`∃_merge`, the image). Relabelling is what `IndexedObs` provides. Separating conjunction is
   the same construction over a span of states rather than of labels (in the main development;
   not shown here).
5. **Steps** come from observations that are a unit or a step followed by an observation
   (`StepObs`), and infinite runs from their finite prefixes (`CompleteSteps`).
6. **Maps between state types** are pulling back and pushing forward along maps of observations,
   so `StateMaps` and `SubsetMaps` come from the same functoriality.

## The result

Every law is proved once, generically, from properties of the observations. A semantics
provides **26 laws** instead of 74, each a simple fact about its observations:

| class | laws | what it says |
| --- | --- | --- |
| `SeqObs` | 7 | a category, with infinite observations having no target |
| `IndexedObs` | 10 | relabelling states and labels is a functor, compatible with sources and targets (3), lifts prefixes and continuations (2), preserves weak pullbacks (1); prefixes are linear, concatenation cancels on the left, a unit has no proper prefix, only units map to units (4) |
| `StepObs` | 6 | an observation is a unit or a step followed by an observation |
| `CompleteSteps` | 3 | observations are determined by, and are limits of, their finite prefixes |

Runs, finite or infinite, are one instance: `Runs σ Agent`, runs over states `σ`, each step
labelled by who took it. Another baseline semantics, with other
kinds of observations, labels or steps, provides these 26 and inherits the whole algebra. Below,
the counts are checked, and a concrete run is shown to be a run of a command.
-/

namespace Showcase.Model

open Obs RGAlgebra

/-! ### The counts, checked -/

open Lean Meta in
/-- The laws a class asks for of its own: its fields that are propositions. -/
def lawCount (n : Name) : MetaM Nat := do
  let env ← getEnv
  let some info := getStructureInfo? env n | throwError "not a structure: {n}"
  let parents := (getStructureParentInfo env n).map (·.projFn)
  info.fieldNames.foldlM (init := 0) fun k f => do
    let some proj := getProjFnForField? env n f | return k
    if parents.contains proj then return k
    let ty ← inferType (← mkConstWithLevelParams proj)
    return if ← forallTelescopeReducing ty fun _ b => isProp b then k + 1 else k

open Lean in
/-- info: [20, 5, 27, 15, 7, 74] -/
#guard_msgs in
#eval show MetaM (List Nat) from do
  let groups := [[``SeqAlgebra, ``RelyGuaranteeAlgebra], [``SeqTests, ``Tests],
    [``Steps, ``SyncSteps, ``AtomicSteps, ``InfiniteSync], [``StateMaps], [``SubsetMaps]]
  let ks ← groups.mapM fun g => g.foldlM (fun k n => return k + (← lawCount n)) 0
  return ks ++ [ks.sum]

open Lean in
/-- info: [7, 10, 6, 3, 26] -/
#guard_msgs in
#eval show MetaM (List Nat) from do
  let ks ← [``SeqObs, ``IndexedObs, ``StepObs, ``CompleteSteps].mapM lawCount
  return ks ++ [ks.sum]

/-! ### The pieces, as defined -/

section Generic

variable {O P : Type*} [SeqObs O P]

/-- Sequential composition is the convolution of concatenation: an observation of `c ⨾ d` is below
one of `c` followed by one of `d` (`Flagged.sq`, concatenation of flagged observations). -/
example (c d : Cmd (Flagged.fails P)) (x : Flagged P) :
    x ∈ (Cmd.seq c d).carrier ↔ ∃ a ∈ c.carrier, ∃ b ∈ d.carrier, x ≤ Flagged.sq a b :=
  Cmd.mem_seq

/-- Commands over any category of observations are a completely distributive lattice with
sequential composition. -/
noncomputable example : SeqAlgebra (Cmd (Flagged.fails P)) := inferInstance

end Generic

variable (S : Type)

/-- Parallel composition over runs is the convolution over the span of relabellings of agents. -/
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

/-! ### A concrete run -/

/-- A run: from `0`, the program steps to `1`, then to `3`, and terminates. -/
def twoSteps : Flagged (Runs ℕ Agent) := ⟨⟨0, .fin [(.prog, 1), (.prog, 3)]⟩, .done⟩

open Steps in
/-- It is a run of "a program step from `0` to `1`, then one from `1` to `3`": a run of the
first step's, and one of the second's, concatenated where one ends and the next begins. -/
example : twoSteps ∈ (π {(0, 1)} ⨾ π {(1, 3)} : Cmd (Flagged.fails (Runs ℕ Agent))).carrier :=
  Cmd.mem_seq.mpr ⟨⟨StepObs.step 0 .prog 1, .done⟩, Cmd.mem_stepCmd.mpr (.inr ⟨0, 1, rfl, le_rfl⟩),
    ⟨StepObs.step 1 .prog 3, .done⟩, Cmd.mem_stepCmd.mpr (.inr ⟨1, 3, rfl, le_rfl⟩),
    by rw [Flagged.sq_done_pos rfl]; rfl⟩

/-- The model is not degenerate: `terminate`, the finite runs only, is strictly below `chaos`,
which also has the infinite ones; so running forever is told apart from terminating, total
correctness from partial. -/
example [Nonempty S] :
    (terminate (α := S) : Cmd (Flagged.fails (Runs S Agent))) < RelyGuaranteeAlgebra.chaos :=
  Run.terminate_lt_chaos

end Showcase.Model
