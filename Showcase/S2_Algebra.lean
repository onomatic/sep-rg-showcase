import RGAlgebra

/-!
# 2. Rely-guarantee algebra, encoded in Lean

Following Hayes and colleagues, programs *and* specifications are elements of one complete
lattice `C` of commands, ordered by refinement (`c ≤ d`: `c` refines `d`), with sequential
composition `⨾`, parallel composition `∥` and weak conjunction `⋒`, related by exchange laws
(`RGAlgebra.RelyGuaranteeAlgebra`). Tests `τ p`, program steps `π r` and environment steps
`ε r` over a state type `α` come in through further classes (`Tests`, `SyncSteps`).

Everything below is proved from the axioms alone, so it holds in every model.
-/

namespace Showcase.Algebra

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra

/-- One of the axioms: parallel and weak conjunction exchange. -/
example {C : Type*} [RelyGuaranteeAlgebra C] (c₀ c₁ d₀ d₁ : C) :
    (c₀ ⋒ d₀) ∥ (c₁ ⋒ d₁) ≤ (c₀ ∥ c₁) ⋒ (d₀ ∥ d₁) :=
  par_conj_exchange _ _ _ _

variable {α : Type} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]
  [InfiniteSync C α]

/-- A specification is a command: a guarantee, a rely and a postcondition, conjoined. -/
example (r g q : Set (α × α)) : (rgt r g q : C) = guar g ⋒ rely r ⋒ tspec q := rfl

/-- Guarantees combine by intersection. -/
example (g₁ g₂ : Set (α × α)) : (guar g₁ : C) ⋒ guar g₂ = guar (g₁ ∩ g₂) :=
  guar_conj_guar g₁ g₂

/-- The rely-guarantee rule for parallel composition, as a refinement between specifications:
each thread relies on what the other guarantees. -/
example (r g₁ g₂ q₁ q₂ : Set (α × α)) :
    (rgt (r ∪ g₂) g₁ q₁ : C) ∥ rgt (r ∪ g₁) g₂ q₂ ≤ rgt r (g₁ ∪ g₂) (q₁ ∩ q₂) :=
  rgt_par_rgt_le r g₁ g₂ q₁ q₂

/-- Closing under a rely distributes over sequential composition. -/
example (r : Set (α × α)) (c d : C) : rely r ⋒ ((rely r ⋒ c) ⨾ (rely r ⋒ d)) = rely r ⋒ (c ⨾ d) :=
  rely_conj_seq r c d

end Showcase.Algebra
