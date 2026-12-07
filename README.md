# sep_alg showcase

Small, self-contained examples of where the `sep_alg` formalisation stands. Each file opens with
a short explanation and builds against the main development, so every example is checked.

| File | Shows |
| --- | --- |
| `Showcase/S1_SepLogic.lean` | Separation logic for any state type with no user input: resources come from the state, and parts separate exactly when their updates commute. The bits of one number, the cases of a sum (through prisms, one points-to for every setter), and fractional permissions per address on a heap. |
| `Showcase/S2_Algebra.lean` | The rely-guarantee algebra in layers, each law a checked example: a lattice of commands, Hoare logic from tests, parallel composition and weak conjunction, rely-guarantee specifications and their sequential and parallel rules. |
| `Showcase/S3_Model.lean` | A model of the algebra from 26 laws about observations instead of 74 (both counted, and checked), by lifting along convolutions; runs as the instance, and a concrete run of a command. |
| `Showcase/S4_Programs.lean` | Ordinary monadic Lean code with a rely-guarantee semantics: programs in `Comp`, specifications in separation logic proved by `rg_vcgen`, threads (on lenses and through prisms), and code in `Option`, `StateM` and `OptionT`. |
| `Showcase/S5_VCGen.lean` | `rg_vcgen` against Lean's `vcgen`: the same programs and claims; what `vcgen` cannot state (interference, a race caught by its guarantee, threads in parallel); and Dafny-style contracts and nondeterminism inside programs. |
| `Showcase/S6_DataRefinement.lean` | Data refinement: a functional coupling by `dr_vcgen`, with threads inside the block; thread-by-thread refinement of a parallel program; a relational coupling at the level of the block. |
| `Showcase/S7_OutsideWorld.lean` | Talking to the outside world: programs written against a free monad of their interactions, run in `IO` and proved in `Comp` under a rely for the rest of the world. A console program, and files shared with other processes, two threads on real files. |
| `Showcase/S8_ZeroPage.lean` | Everything together: the 6502 loop clearing the zero page, beside a device thread, specified in separation logic and proved by `rg_vcgen`, the parallel composition included; only arithmetic is left to the user. |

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
- Data refinement and separation logic do not meet yet: couplings are relations on states, not
  assertions.
- A method's contract (S5) is used at a call through the contract as a program and the
  monotonicity of `bind`, not as a registered specification.
- What talking to the outside world trusts (S7) is the table pairing each interaction's meaning
  in `IO` with its meaning in `Comp`, checked by eye.
