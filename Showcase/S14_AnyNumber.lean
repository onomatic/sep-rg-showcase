import RGAlgebra

/-!
# 14. Any number of threads

A worker increments a shared counter in one atomic step. Running any finite number of them in
parallel, none included (`parStar`), beside an environment that only increases the counter:

    parStar worker ≤ rgt grows grows grows

together they only increase the counter, and they terminate, having increased it or left it
alone. `parStar c` is any number of copies of `c` in parallel: no copies, or one beside any
number (`parStar_unfold`), the least fixed point of `X ↦ skip ⊔ c ∥ X` (`parStar_eq_lfp`), so it
is the recursion that spawns threads.

The proof is the rule for any number of copies (`rgt_introduce_parStar`): each worker relies on
the environment and on the other workers, and all of them guarantee only to increase the counter.
Here these are all the same relation, `grows`. What is left is about one worker (`worker_spec`)
and about none (`skip_spec`), from the lemmas for a padded step and for idling.

Each run has finitely many workers, however many. Infinitely many threads at once would need an
infinitary law, and could not terminate if each must act.
-/

namespace Showcase.AnyNumber

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Steps

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set ℕ)] [SyncSteps C ℕ]
  [InfiniteSync C ℕ]

/-- The counter only grows. -/
def grows : Set (ℕ × ℕ) := {x | x.1 ≤ x.2}

instance : SetRel.IsRefl grows := ⟨fun n => le_refl n⟩
instance : SetRel.IsTrans grows := ⟨fun a b c (h₁ : a ≤ b) (h₂ : b ≤ c) => le_trans h₁ h₂⟩

/-- A worker: increment the counter in one step, while others may act around it. -/
def worker : C := pstep {x | x.2 = x.1 + 1}

omit [InfiniteSync C ℕ] in
/-- One worker only increases the counter. -/
theorem worker_spec : (worker : C) ≤ rgt grows grows grows := by
  refine (pstep_le_rgt_rely ?_).trans (rgt_mono ?_)
  · rintro ⟨a, b⟩ (h | (h : b = a + 1))
    · exact le_of_eq h
    · exact (show a ≤ b by omega)
  · rintro ⟨a, d⟩ ⟨c, ⟨b, (hab : a ≤ b), (hbc : c = b + 1)⟩, (hcd : c ≤ d)⟩
    exact (show a ≤ d by omega)

omit [InfiniteSync C ℕ] in
/-- No workers leave the counter alone. -/
theorem skip_spec : (skip : C) ≤ rgt grows grows grows :=
  skip_le_idle.trans (idle_le_rgt_rely fun x (h : x.1 = x.2) => le_of_eq h)

/-- **Any number of workers only increase the counter.** -/
theorem workers_spec : parStar (worker : C) ≤ rgt grows grows grows := by
  have h := rgt_introduce_parStar (C := C) grows grows grows skip_spec
  rw [Set.union_self] at h
  exact (parStar_mono worker_spec).trans h

/-- Any number of workers: none, or one beside any number. -/
example : parStar (worker : C) = skip ⊔ worker ∥ parStar worker := parStar_unfold worker

end Showcase.AnyNumber
