import SepAlg.LensLogic
import SepAlg.Tactic

/-!
# 1. A general separation logic, with general tactics

Assertions over *any* commutative partial monoid of resources form a quantale
(`SepAlg.Assertion ρ`), so every connective of separation logic is a quantale operation and its
laws are quantale lemmas: nothing is proved per application. Every state type has a canonical
partial monoid of resources, so footprints come from the state itself, here from lenses.

The tactics are generic too. `sep_solve` is two tactics that know nothing about separation logic:
`ac_cancel`, cancelling common factors of any monotone associative commutative operator, and
`residuate`, using any residuation adjunction (the wand, or Heyting implication).
-/

namespace Showcase.SepLogic

open SepAlg SepAlg.LensRes Optics PointedResource

/-! ### Entailments over any resource algebra -/

section Generic

variable {ρ : Type} [partial_semigroup ρ] [partial_monoid ρ] [commutative_partial_semigroup ρ]
variable (A B C D : Assertion ρ)

/-- Rearranging up to associativity and commutativity. -/
example : A * (B * C) ≤ C * A * B := by sep_solve

/-- The side entailment of applying a local triple in a larger context: frame `B` through. -/
example : A * B ≤ A * (C -∗ C * B) := by sep_solve

/-- Cancellation leaves the residual entailment as the goal. -/
example (h : B ≤ D) : A * B * C ≤ C * (D * A) := by
  sep_cancel
  exact h

end Generic

/-- The same cancellation tactic on another operator altogether: joins in a lattice. -/
example {L : Type} [Lattice L] (a b c d : L) (h : b ≤ d) : a ⊔ b ⊔ c ≤ c ⊔ (d ⊔ a) := by
  ac_cancel [le_refl a, le_refl c, h]

/-! ### A program over a record, with footprints from lenses

The state is a pair of naturals; `x := 1; y := 2` is verified from a triple about each field
alone. No resource algebra is defined for the record. -/

abbrev St := ℕ × ℕ

def xL : LawfulLens St ℕ where
  get := Prod.fst
  set p v := (v, p.2)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

def yL : LawfulLens St ℕ where
  get := Prod.snd
  set p w := (p.1, w)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- `x := 1; y := 2`. -/
def prog : St → St := setTo yL 2 ∘ setTo xL 1

/-- Each local triple is applied in the larger context; the side entailments are closed by
`sep_solve`. -/
theorem prog_spec : Triple ((xL ↦ₐ 0) * (yL ↦ₐ 0)) prog ((xL ↦ₐ 1) * (yL ↦ₐ 2)) :=
  ((triple_set xL 0 1).apply (R := (xL ↦ₐ 1) * (yL ↦ₐ 0)) (by sep_solve)).seq
    ((triple_set yL 0 2).apply (by sep_solve))

end Showcase.SepLogic
