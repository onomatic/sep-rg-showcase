# sep_alg showcase

Small, self-contained examples of where the `sep_alg` formalisation stands. Each file opens with
a short explanation and builds against the main development, so every example is checked.

| File | Shows |
| --- | --- |
| `Showcase/S1_SepLogic.lean` | Separation logic for **any state type with no user input**: no resource algebra to design, no encoding of partial ownership. Resources and footprints come from the state; two parts separate exactly when their updates commute. So reasoning can be as fine-grained as the updates allow without changing the representation: the bits of a single natural number are owned separately, and a program setting two bits is verified bit by bit. Footprints can also come from prisms: the two cases of a tagged value (`ℕ ⊕ Bool`) are owned separately on the same state, each update being a no-op in the other case; one points-to `o ↦ₐ v` serves lenses and prisms alike; a program updates both cases in turn with no test of which holds, and the postcondition resolves it. Fractional permissions per address, by extending the state: on a heap `ℕ → Bool`, the extended state holds a copy of the heap for each share, and a share of an address is that address in some of the copies. Shares of different addresses separate whatever the shares; one address's shares split and join as slices, and split again without end; writing needs every copy, reading one; and assertions about the extended state come back to the heap through `embed`, where the shares agree on the value. Laws proved once (assertions form a quantale); generic tactics (`ac_cancel`, `residuate`) give `sep_solve`. |
| `Showcase/S2_Algebra.lean` | The rely-guarantee algebra (after Hayes and colleagues) built up in layers, each with its logic: a complete lattice of commands (choice over any family); sequential composition and tests, giving Hoare logic as `τ p ⨾ c ≤ c ⨾ τ q`, with the conditional and while rules derived; parallel composition, weak conjunction and the exchange laws; then program and environment steps, and rely-guarantee specifications as commands (`rgt r g q = guar g ⋒ rely r ⋒ tspec q`). Each law is a checked `example`. |
| `Showcase/S3_Model.lean` | Why a model is hard and how `Obs` makes it cheap. The algebra asks for 80 laws (beyond the lattice). Instead: observations form a category (infinite ones have no target), ordered by prefix; flag each with how it ends; commands are lower sets of flagged observations, a completely distributive lattice for free; `⨾` is a convolution, and `∥` a convolution over a span of relabellings (weak conjunction is the identity span; separating conjunction the same over states). A semantics then provides 30 simple laws about its observations and inherits all 80. Runs are one instance. |
| `Showcase/S4_Programs.lean` | Ordinary monadic Lean code gets a rely-guarantee semantics automatically, and need not be written with it in mind. Programs in `Comp` over an opaque state read and write variables given as lenses (a program needs only lenses for its variables), branch, loop and fork threads, and reduce mechanically to terms of the algebra: the runs of a program are shown as a term, with reads as tests, writes as padded steps, `bind` as `⨾`, `if` as a case split and loops as `iter`. Their specifications are in separation logic, families of ordinary triples over frames, proved by `rg_vcgen`: the precondition `x ↦ a ∗ y ↦ b` carries the separateness of the variables, and is satisfiable exactly when their updates commute. The same points-to works through prisms: two threads each set one case of S1's tagged value, in parallel. Code in `Option` is carried into `Comp` by a monad morphism (failure becomes abort); `OptionT` over a monad that reduces to `Comp` instead keeps its short-circuiting semantics (failure returns `none`, skipping the rest). Code using Lean's own `get`/`modify` runs in `StateM` and is verified in `Comp`, each state operation an atomic step. Talking to the outside world, which `IO` cannot be verified for since its primitives are opaque: a console program (ask a name, read it, answer) is written against a free monad of its interactions, reading and writing lines. Each interaction gets a meaning in `IO` (standard input and output) and one in `Comp` (a step on a model of the world: input still to be read, output written), a table that is the one trusted part. The same program term is run in `IO` on given input and, reduced to `Comp` steps, proved under a rely saying what the rest of the world may do: more input may arrive, and nobody else writes to the program's output. Then files shared with other processes: writing a file and reading it back returns what was written, which holds only if nobody else writes the file in between, a fact about the rest of the system that the rely states. Two threads, each guaranteeing to write only its own file, meet each other's rely, so both round trips are proved one thread at a time; they run on real files in two `IO` tasks. |
| `Showcase/S5_VCGen.lean` | `rg_vcgen` against Lean's own `vcgen` (the successor of `mvcgen`). The same programs, written once against Lean's monad classes (straight-line code, a `for` loop, exceptions), are proved by `vcgen` in `StateM` and by `rg_vcgen` in `Comp` with the same claims, and a feature table compares the two. Then what `vcgen` cannot state: the loop proved while other threads increase the counter (rely and guarantee); a read-then-write version, which `vcgen` proves like the original, caught because its write can lower the counter (it cannot keep the guarantee); and two threads in parallel, each owning a counter, proved one at a time by the rely-guarantee rule and run in `IO`. Contracts and nondeterminism written into programs, as in Dafny: `assert` and `assume` statements, a method with `requires` and `ensures` (relating to the entry state, Dafny's `old`), the contract as a program of its own that code refines and that a program may use before the code exists, and nondeterministic choice, `if *` and `var k :| P k`; all commands of the algebra, proved by `rg_vcgen`. |
| `Showcase/S6_DataRefinement.lean` | Data refinement of encapsulated data. A functional coupling: `dr_vcgen` on a hidden counter, with two threads inside the block, and thread-by-thread refinement of a parallel program by a parallel program (`CoupledRef`). A truly relational coupling (parity, a function in neither direction) by the block-level rule. |

## Building

The project depends on a checkout of the main development next to it, and shares its build and
its Mathlib:

```
work/
  sep_alg_formalisation/   -- built with `lake build`
  sep_alg_showcase/        -- this repository
```

```sh
cd sep_alg_showcase
lake build
```

## Where things live in the main development

- Separation logic: `SepAlg/Logic.lean`, `SepAlg/Tactic.lean`; on programs over lenses,
  `SepRG` with `rg_vcgen`.
- The algebra: `RGAlgebra/Basic.lean` (axioms), `RGAlgebra/RGSpec.lean` (rely-guarantee
  specifications).
- The model: `Obs/` (`Obs/Run.lean` for runs, `Obs/RGA.lean` for the instance).
- Programs: `RGAlgebra/Comp.lean`, `RGAlgebra/RGInterp.lean`, `RGAlgebra/World.lean`.
- Verification conditions: `RGAlgebra/RGVCGen.lean`.
- Data refinement: `RGAlgebra/DataReif.lean`, `RGAlgebra/CoupledRef.lean`, and the design notes
  in `docs/DataRefinement.md`.

## Limits worth stating

- Thread-by-thread refinement (`CoupledRef`) quantifies over every abstract trajectory that stays
  coupled, so it is exact for retrieve functions and ghost state, not relational couplings; those
  are handled at the level of the whole block. Program-against-program refinement is lockstep,
  one concrete step per abstract step.
- The separation logic of `SepAlg` has no step-indexing, higher-order ghost state or invariants.
