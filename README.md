# sep-rg showcase

Small, self-contained examples of where three Lean 4 libraries stand:
[`sep-alg`](https://github.com/onomatic/sep-alg) (separation logic for any state type),
[`rg-algebra`](https://github.com/onomatic/rg-algebra) (a rely-guarantee algebra for concurrent
programs) and [`sep-rg`](https://github.com/onomatic/sep-rg) (separation logic on those
programs). Each file opens with a short explanation and builds against the libraries, so every
example is checked. How the separation logic here differs from Iris's, an assertion language on
its own rather than one tied to its program logic, is set out in [`Iris.md`](Iris.md).

| File | Shows |
| --- | --- |
| `Showcase/S1_SepLogic.lean` | Separation logic for any state type with no user input: resources come from the state, and parts separate exactly when their updates commute. The bits of one number, the cases of a sum (through prisms: one points-to for every setter, anything with an update of a focus), and fractional permissions per address on a heap. Working inside an entailment as a proof mode would, by lattice laws: big separating conjunctions as `Finset.prod`, `sep_pull`, named resources with `sep_mp h using [x, y] as q`, `grw_in` and the search `sep_auto`. |
| `Showcase/S2_Algebra.lean` | The rely-guarantee algebra in layers, each law a checked example: a lattice of commands, Hoare logic from tests, parallel composition and weak conjunction, rely-guarantee specifications and their sequential and parallel rules. The tactics S1 uses inside entailments, used inside refinements between commands: they are lattice-theoretic. |
| `Showcase/S3_Model.lean` | A model of the algebra from 26 laws about observations instead of 67 (both counted, and checked): commands are lower sets of observations, and the operations convolutions over them. Runs, finite or infinite traces, are the instance; a concrete run of a command. |
| `Showcase/S4_Programs.lean` | Ordinary monadic Lean code with a rely-guarantee semantics: programs in `Comp`, specifications in separation logic proved by `rg_vcgen`, threads (on lenses and through prisms), and code in `Option`, `StateM` and `OptionT`. |
| `Showcase/S5_VCGen.lean` | `rg_vcgen` against Lean's `vcgen`: the same programs and claims; what `vcgen` cannot state (interference, a race caught by its guarantee, threads in parallel); and Dafny-style contracts and nondeterminism inside programs. |
| `Showcase/S6_DataRefinement.lean` | Data refinement: what clients observe of a concrete block is what they observe of the abstract one (`Implements`). A functional coupling by `dr_vcgen`, with threads inside the block; thread-by-thread refinement of a parallel program; a relational coupling at the level of the block; sequence numbers implementing an append-only log by a forward simulation, program against program, with checks that fail together; two issuers at once implementing two appenders at once, refined thread by thread along the simulation; `coupled_vcgen` and `dr_vcgen sim` walk the two programs in step. |
| `Showcase/S7_OutsideWorld.lean` | Talking to the outside world: programs written against a free monad of their interactions, run in `IO` and proved in `Comp`, a shallow embedding of `IO`'s semantics, under a rely for the rest of the world. A console program, and files shared with other processes, two threads run on files. |
| `Showcase/S8_ZeroPage.lean` | Everything together: the 6502 loop clearing the zero page, beside a device thread, specified in separation logic and proved by `rg_vcgen`, the parallel composition included; left to the user are the loop's invariant, two values and arithmetic. |
| `Showcase/S9_CodePointers.lean` | Code in the heap, without step-indexing: a machine whose heap holds code, run by jumping through pointers. One rule for the fetch–execute loop, from a set of codes fixed in advance and checked one by one, stated with sets of states and in separation logic. Landin's knot (a factorial that recurses only through a pointer) proved total, beside a thread that hot-swaps the code. |
| `Showcase/S10_Locks.lean` | A spinlock and the two counters it keeps equal, in two styles. Rely-guarantee: the whole thread by `rg_vcgen`, each step checked against the lock protocol from the states it can be taken in (Jones's rule), so a guarantee can depend on who holds the lock. Separation logic: the critical section proved by ownership as if alone, put under the lock by concurrent separation logic's rule, here a lemma: a triple whose runs stay where the lock is held needs its rely and guarantee only from there; and the whole thread in one `rg_vcgen` call, which applies that rule itself, calling the section by its specification from the phase where the lock is held. How the two relate in the one algebra: the same statement proved both ways, ownership as a rely and guarantee that do not change over time, and a lock's phases as where they meet. Partial correctness: a thread may spin forever. |
| `Showcase/S11_TreeSearch.lean` | A binary search tree searched while other threads insert keys into it. The specification is the naive sequential search on a plain tree, a key or nothing at each path: alone, on a binary search tree, it answers exactly whether the key is in it. Two lock-based refinements, written over the real state (the slots and their locks) and seeing it through a lens, so they cannot touch anything else. Their proofs add a ghost set of the keys whose insertion has finished, which no program reads or writes. Beside inserting writers, both answer yes only if the key is finished by the end, no only if it was not finished at the start. Coarse-grained: the naive search unchanged under one lock for the whole tree, the specification's proof reused by S10's rule for a critical section. Fine-grained: hand over hand with a lock per slot, by the invariant that the key, if finished at the start, lies below the slot held, while writers work elsewhere in the tree. The writers are a rely: they keep to the locks, only add keys, never move a finished one, and leave a key half written only where they hold the lock. The real programs, over the slots and locks alone, run on the proofs' state with their own steps keeping the ghost set, refine the ones proved, so they answer alike; pushed forward onto the real state, the ghost set is hidden from the statement too, and among writers keeping to the discipline each search answers rightly of the real tree. Partial correctness. |
| `Showcase/S11_TreeWriters.lean` | The writers of S11 as programs: many writers, each with its own name, each inserting a key under either discipline (the whole tree's lock, or hand over hand), each keeping to what the searcher and the other writers rely on. A writer walks down as the naive search does, and writing the key at the empty slot where it lies keeps the finished keys a search tree. The searcher beside the writers is a closed system; with the ghost set hidden, it is a specification over the real tree alone: the search answers rightly, and every writer's key is in the tree at the end. |
| `Showcase/S12_Spans.lean` | One shape for several operators: pull two commands back to the apex of a span, conjoin them weakly, push forward. Parallel composition is this over the labels of two threads, not a primitive, with its laws (associativity, the unit `skip`) theorems about relabelling, and over runs it is the model's `∥`. Weak conjunction is the identity span; separation of a pair of cells, one command on each; liberating a variable, septraction and coimplication by the unit of `⋒` over the span that forgets it. |
| `Showcase/S13_BoundedBuffer.lean` | A bounded buffer, a producer and a consumer in parallel, implements a queue: whatever clients see of the buffer's pair of threads, through the input and output cells, they see of the same pair over a plain list. The threads are programs with Lean's `repeat`; the consumer waits by having no step until something is there. One `dr_vcgen sim` call reduces the programs to commands, splits the threads, steps through the loops and checks the guarantees, along the coupling that the queue is the window between head and tail; what it leaves is about the data, from two facts: enqueueing appends to the window, dequeueing takes its head. |
| `Showcase/S14_AnyNumber.lean` | Any finite number of workers in parallel, none included, each incrementing a shared counter in one step: together, beside an environment that only increases it, they only increase it and terminate. Any number of copies, `parStar`, is the least fixed point of `X ↦ skip ⊔ c ∥ X`, the recursion that spawns threads; the proof is its rule, each copy relying on the environment and the others, with what is left about one worker and about none. |
| `Showcase/S15_SLCoupling.lean` | A coupling in separation logic: two hidden counters in one state, the second represented doubled, and their published sum. The coupling is an assertion on the two states together, one coupled pair of cells for each part; each counter's step is simulated under its own pair alone, publishing under the whole, and the three combine by ownership (`LocalSim.sep`), with no product decomposition of the states. The agreement of the published values is a pair of its own, so the side conditions about what clients see come from the coupling's shape; `dr_vcgen sim` does the rest. |
| `Showcase/S16_CLH.lean` | The CLH queue lock, ported from the AFP entry *Rely-Guarantee Verification of the CLH and MCS Locks* (Colvin, Heiner, Höfner, Su): the same state, ghost queue, invariant and per-thread contracts, the same assertions between atomic steps, and the same theorems: acquiring ends at the head of the queue, releasing hands the lock on and takes the predecessor's node, and any number of threads acquiring and releasing forever keep to their guarantees. Partial correctness, as in the original. |
| `Showcase/S17_MCS.lean` | The MCS queue lock, ported from the same AFP entry, in both its versions: the intermediate one, with the queue as a list of threads, each telling its predecessor it is there and the last emptying the queue by compare-and-swap; and the concrete one, with each thread's node on the heap pointing to its successor's, the tail to the last node, and the queue of threads as ghost state. Its rely is not the others' guarantee read backwards, and not transitive; the others' guarantees imply it between states of the invariant. The same theorems as the original, with the rules for steps, tests, spinning and parallel composition stated for any state type. |
| `Showcase/S18_CLHRefines.lean` | The CLH lock refines the abstract queue lock of the same AFP entry, which the original does not prove: under the coupling that the abstract queue is CLH's ghost queue, each step that changes the queue refines the abstract step, and the others idle; the spin refines the abstract spin in the phase where the thread is queued, which its own steps and its rely keep; and any number of threads in parallel refine abstract threads, each refined along its own rely, composed by a rely-guarantee rule for coupled refinement. So, run from its start with nothing else running, every sequence of ghost queues of the CLH threads is one the abstract threads go through. The theorems are of S16's program itself, whose runs are padded steps, and every law they assume holds over runs, the library's semantics, where the final theorem is restated. |
| `Showcase/Axioms.lean` | What it all rests on: every declaration here uses only Lean's own axioms, `propext`, `Classical.choice` and `Quot.sound`, checked when the file builds. |

## Building

Lean `v4.36.0-rc2` and Mathlib `v4.36.0-rc2`, through `sep-rg`, which brings the other two:

```sh
lake exe cache get
lake build
```

## Where things live in the libraries

Paths under `SepAlg/` are in `sep-alg`; under `RGAlgebra/`, `Obs/` and `RGAlgebraTest/` in
`rg-algebra`; under `SepRG/` in `sep-rg`.

- Separation logic: `SepAlg/Logic.lean`, `SepAlg/Tactic.lean`; for programs, `SepRG/`, proved
  by `rg_vcgen`.
- The algebra: `RGAlgebra/Basic.lean` (axioms), `RGAlgebra/RGSpec.lean` (rely-guarantee
  specifications).
- The model: `Obs/` (`Obs/Run.lean` for runs, `Obs/RGA.lean` for the instance).
- Programs: `RGAlgebra/Comp.lean`, `RGAlgebra/RGInterp.lean`, `RGAlgebra/World.lean`.
- Verification conditions: `RGAlgebra/RGVCGen.lean`.
- Data refinement: `RGAlgebra/Presheaf/`, starting from `rg-algebra`'s `docs/Map.md`, which
  says which theorem and tactic fit which situation; the design notes are in
  `docs/DataRefinement.md`. Couplings in separation logic: `SepRG/SLCoupling.lean`.

## Limits worth stating

- Runs are compared step for step. The model's traces are not closed under stuttering (adding
  steps that change nothing) or mumbling (merging consecutive steps into one), as Brookes's
  transition traces are. So in coupled refinement (`CoupledRef`) each concrete step, the
  program's or the environment's, is paired with one abstract step of the same kind, and the
  coupling and the abstract program must both allow the pair. This is not lockstep as such: a
  concrete step that leaves the abstract state alone is matched whenever the abstract program
  allows a step that changes nothing there, as a rely-guarantee specification with a reflexive
  guarantee does, or a padded step (`pstep`) or idling (`idle`); a bare abstract step (`atom`)
  does not. Mumbling is likewise a choice made in the abstract program: one concrete step
  matches `step r ⨾ step s` when the abstract program offers `step r ⨾ step s ⊔ step (r ∘ s)`.
  Closing every specification under it would be unusual for concurrency, since a specification
  could then run the whole program as one atomic step; how much it is worth in practice is
  unexplored. Atomicity refinement in the usual direction, fine-grained concrete steps refining
  an atomic abstract one, is stuttering around a linearisation point, with the coupling relating
  the intermediate states to the unchanged abstract state (`SepRG.DataRef`). Stuttering is
  otherwise handled by explicit padding and by equality under a rely (`RelyClose`), not by a
  closure built into the model.
- Thread-by-thread refinement (`CoupledRef`) quantifies over every abstract trajectory that stays
  coupled, so it is exact for retrieve functions and ghost state. For a relational coupling, the
  refinement along a forward simulation (`CoupledRefS`) compares only the runs the simulation
  chooses (S6). Each thread's environment then includes its own steps of the simulation, a
  coarser split than the other thread's steps alone.
- There is no step-indexing. Code in the heap is verified through a set of codes fixed in advance
  (S9); a set the specification must define in terms of itself, as for semantic types of
  higher-order functions or propositions stored in the heap, is out of reach (`Iris.md`). This
  limits modular specifications of higher-order libraries for every client, and metatheory such
  as type soundness, rather than the verification of a fixed program.
- S9's knot is proved with sets of states. Its rule for the fetch–execute loop is also stated
  in separation logic (`runFrom_sl`), but the knot's two bodies are checked against the
  set-based version only.
- Data refinement and separation logic meet at the simulation (S15): a coupling is an assertion,
  and the simulation splits by ownership. Coupled refinement of the programs themselves, thread
  by thread (`CoupledRefS`), still splits states as products, so threads on separate cells of
  one state are not yet refined by ownership.
- S11's searches and writers are partial correctness, as a thread may hold a lock forever. Each
  writer inserts one key, and the closed system starts from states with nothing half written.
- A method's contract (S5) is used at a call through the contract as a program and the
  monotonicity of `bind`, not as a registered specification.
- Talking to the outside world (S7) is a shallow embedding of the `IO` monad's semantics: proofs
  are about each interaction's meaning in `Comp`, which stands for what it does in `IO`; nothing
  is claimed of executable code or external files.
