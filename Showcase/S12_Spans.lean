import RGAlgebra
import Obs

/-!
# 12. One shape: parallel composition, separation and liberation as spans

Several operators of the algebra are the same construction. Given a span, two commands are
pulled back to its apex, conjoined weakly, and pushed forward:

    c ⊗ d = h_! (f* c ⋒ g* d).

The operators differ only in the span:

| operator | span |
| --- | --- |
| parallel composition `∥` | the labels of two threads, their views and their merge |
| weak conjunction `⋒` | the identity |
| separating conjunction `⊛` | a split of a state into parts, and their merge |
| septraction `-⊛`, coimplication `❀∗` | the same split, the legs rearranged |
| liberation of a variable | the span forgetting it |

1. **Parallel composition is not a primitive.** Commands come over label types (`Labelled`),
   with relabelling along maps of labels. Over the labels of one thread, the program and its
   environment, `c ∥ d` pulls `c` back as the left thread of two and `d` as the right one,
   conjoins them, and forgets which thread acted (`Labelled.par`). Its laws are theorems about
   relabelling: commutativity by swapping the threads, associativity from three threads by
   Beck–Chevalley, `skip` the unit since a thread whose partner only lets its environment act is
   running alone. Commands over runs are an instance, and there it is the runs model's `∥`.
2. **Separation and liberation are the same shape over states.** Over a product of states,
   `⊛` puts one command on each component. Liberating a variable takes a part out by
   septraction, the unit of `⋒` over the span forgetting the variable, and puts an arbitrary one
   back by coimplication, its right adjoint (`Presheaf.cyl_eq_lib`).
-/

namespace Showcase.Spans

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Steps SyncSteps

/-! ## 1. Parallel composition, over thread labels -/

section Par

variable {K : Type → Type} [∀ L, ConjAlgebra (K L)] [Labelled K]

/-- Parallel composition is the span over two threads. -/
example (c d : K Thread) :
    Labelled.par c d = Labelled.push Thread2.merge
      (ConjAlgebra.conj (Labelled.pull Thread2.fst c) (Labelled.pull Thread2.snd d)) := rfl

/-- Commutative, by swapping the threads. -/
example (c d : K Thread) : Labelled.par c d = Labelled.par d c := Labelled.par_comm c d

/-- Associative, from three threads read as two in either bracketing. -/
example (c d e : K Thread) :
    Labelled.par (Labelled.par c d) e = Labelled.par c (Labelled.par d e) :=
  Labelled.par_assoc c d e

variable {σ : Type} [∀ L, SeqTests (K L) (Set σ)] [LabelledSteps K σ]

/-- `skip` is its unit: a thread whose partner only lets the environment act runs alone. -/
example (c : K Thread) : Labelled.par Labelled.skip c = c := Labelled.skip_par c

/-- So the commands of one thread form a rely-guarantee algebra with `∥` the span. -/
noncomputable example : RelyGuaranteeAlgebra (K Thread) := Labelled.rga K

end Par

/-- Over runs, the span is the runs model's `∥`. -/
example (S : Type) (c d : Obs.Cmd (Obs.Flagged.fails (Obs.Runs S Thread))) :
    Labelled.par (K := fun L => Obs.Cmd (Obs.Flagged.fails (Obs.Runs S L))) c d = c ∥ d :=
  Obs.Cmd.labelled_par c d

/-! ## 2. Weak conjunction, separation and liberation, over states -/

section States

variable {K : Type → Type} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K]

/-- Weak conjunction is the identity span. -/
example {σ : Type} (c d : K σ) : Presheaf.conv id id id c d = c ⋒ d := Presheaf.conv_id c d

/-- Separation of a pair of cells: `c` on the first, `d` on the second, at once. -/
noncomputable def sepCells {α β : Type} (c : K α) (d : K β) : K (α × β) :=
  Presheaf.conv Prod.fst Prod.snd id c d

/-- A step on each cell is one step on the pair, in both relations at once. -/
example {α β : Type} (r : Set (α × α)) (s : Set (β × β)) :
    sepCells (π r : K α) (π s : K β) = π {x | (x.1.1, x.2.1) ∈ r ∧ (x.1.2, x.2.2) ∈ s} := by
  rw [sepCells, Presheaf.conv, Presheaf.pull_step, Presheaf.pull_step, conj_step_step,
    Presheaf.push_id]
  rfl

/-- **Liberating a variable is septraction and coimplication**: take out the unit of `⋒` over
the span forgetting the variable, and put an arbitrary one back. -/
example {σ V : Type} [Vars σ V] (x : V) (c : K σ) :
    Presheaf.cyl x c = Presheaf.lib (id : σ → σ) id (rest x) (chaos : K σ) c :=
  Presheaf.cyl_eq_lib x c

end States

end Showcase.Spans
