import SepAlg.LensLogic
import SepAlg.Prism
import SepAlg.Tactic

/-!
# 1. Separation logic for any state type, with no user input

Separation logic usually needs a resource algebra designed for the application: a way to split
the state into parts, and to own part of it (heaps with disjoint domains, fractional
permissions, cameras in Iris). Here none is designed. For **any** state type `σ`:

* the resources come from the state itself: a resource is the current state together with a
  footprint, a set of updates closed under commutation (`SepAlg.closedResource σ`);
* two resources separate exactly when their updates commute, so separation *falls out* of
  commutation of updates rather than being encoded in the representation;
* assertions over any such resources form a quantale (`SepAlg.Assertion`), so the frame rule,
  sequencing and every connective's laws are proved once, for all state types.

A footprint can be given by a lens, and any lawful lens will do. So reasoning can be as
fine-grained as the updates allow, without changing how the state is represented: below, the
bits of a single natural number are separately owned, and a program setting two of them is
verified bit by bit, with no algebra of partial integers.

A footprint can also be given by a prism, "the contents, if the value is in this shape". Then
separation is between the alternatives of a sum, not between locations: the cases of one tagged
value are owned separately, on the same state, and updated one at a time.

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

/-! ### Bitwise separation on a single natural number

The state is one `ℕ`. Each bit is a lens; distinct bits are independent because flipping one
commutes with flipping another. That is all the user supplies: no resource algebra for integers,
no representation of partial ownership. -/

/-- Set bit `i` of `n` to `b`: flip it if it differs. -/
def setBit (i n : ℕ) (b : Bool) : ℕ := if n.testBit i = b then n else n ^^^ 2 ^ i

theorem testBit_setBit (i j n : ℕ) (b : Bool) :
    (setBit i n b).testBit j = if j = i then b else n.testBit j := by
  unfold setBit
  split_ifs with h hj hj <;> simp_all [Nat.testBit_xor, Nat.testBit_two_pow]
  all_goals grind

/-- The lens onto bit `i`. -/
def bitL (i : ℕ) : LawfulLens ℕ Bool where
  get n := n.testBit i
  set := setBit i
  get_set n b := by simp [testBit_setBit]
  set_get n := by simp [setBit]
  set_set n b b' := Nat.eq_of_testBit_eq fun j => by
    simp only [testBit_setBit]
    split_ifs <;> rfl

/-- Updates of different bits commute. -/
theorem bitL_independent {i j : ℕ} (h : i ≠ j) : Independent (bitL i) (bitL j) :=
  fun g g' n => Nat.eq_of_testBit_eq fun k => by
    simp only [Lens.over, bitL, testBit_setBit]
    split_ifs <;> simp_all

/-- Set bits 0 and 3. -/
def setBits : ℕ → ℕ := setTo (bitL 3) true ∘ setTo (bitL 0) true

/-- Verified bit by bit: each update is specified on its own bit, and applied in the larger
context. -/
theorem setBits_spec :
    Triple ((bitL 0 ↦ₐ false) * (bitL 3 ↦ₐ false)) setBits
      ((bitL 0 ↦ₐ true) * (bitL 3 ↦ₐ true)) :=
  ((triple_set (bitL 0) false true).apply (R := (bitL 0 ↦ₐ true) * (bitL 3 ↦ₐ false))
      (by sep_solve)).seq
    ((triple_set (bitL 3) false true).apply (by sep_solve))

/-- The precondition is not vacuous: the two bits separate, because their updates commute. -/
example : ∃ r, ((bitL 0 ↦ₐ false) * (bitL 3 ↦ₐ false)) r :=
  ⟨_, pt_sep_satisfiable (bitL_independent (by decide)) false false⟩

/-- And the triple is about actual runs of the program on numbers. -/
example {n : ℕ} (hn : n ∈ embed ((bitL 0 ↦ₐ false) * (bitL 3 ↦ₐ false))) :
    setBits n ∈ embed ((bitL 0 ↦ₐ true) * (bitL 3 ↦ₐ true)) :=
  setBits_spec.sound hn

/-! ### Prisms: separating the cases of a sum

The state is one tagged value, a number or a boolean: exactly one case holds at a time. Each
case gets a conditional cell through a prism: `leftC n`, "if it is a number, it is `n`", and
`rightC b`, "if it is a boolean, it is `b`".

An update through one prism is a no-op when the value is in the other case, so the two cells'
updates commute, and the cells *separate*, on one and the same state. Their separating
conjunction owns a number and a boolean, a product, although the state holds only one of
them. The program updates each case in turn, with no test of which case holds, each step
verified against its own cell alone; the postcondition then resolves which case it was. -/

abbrev Tag := ℕ ⊕ Bool

/-- The number, if it is one. -/
def leftP : Prism Tag ℕ where
  matchS
    | .inl n => .inl n
    | .inr b => .inr (.inr b)
  build := .inl

/-- The boolean, if it is one. -/
def rightP : Prism Tag Bool where
  matchS
    | .inr b => .inl b
    | .inl n => .inr (.inl n)
  build := .inr

theorem leftP_wf : leftP.WellFormed :=
  ⟨fun _ => rfl, by rintro (_ | _) _ h <;> cases h; rfl, by rintro (_ | _) _ h <;> cases h; rfl⟩

theorem rightP_wf : rightP.WellFormed :=
  ⟨fun _ => rfl, by rintro (_ | _) _ h <;> cases h; rfl, by rintro (_ | _) _ h <;> cases h; rfl⟩

/-- `leftC n`: if the value is a number, it is `n`. -/
abbrev leftC (n : ℕ) := cpt leftP_wf (idLens Tag) n

/-- `rightC b`: if the value is a boolean, it is `b`. -/
abbrev rightC (b : Bool) := cpt rightP_wf (idLens Tag) b

/-- Set the number, if it is one: otherwise nothing happens. -/
def setLeft (n : ℕ) : Tag → Tag := condOver (idLens Tag) leftP fun _ => n

/-- Set the boolean, if it is one. -/
def setRight (b : Bool) : Tag → Tag := condOver (idLens Tag) rightP fun _ => b

/-- The two cases separate: updating one is a no-op in the other, so the updates commute. -/
theorem cases_separate (n : ℕ) (b : Bool) :
    condMapsTo leftP_wf (idLens Tag) n ## condMapsTo rightP_wf (idLens Tag) b :=
  condMapsTo_D _ _ (fun _ _ s => by cases s <;> rfl) n b

/-- So the precondition is not vacuous: one state, owned as a number and a boolean. -/
example : ∃ r, (leftC 0 * rightC false) r :=
  ⟨_, cpt_sep_satisfiable 0 false (cases_separate 0 false)⟩

/-- Update both cases, one at a time, without testing which one holds. -/
def update : Tag → Tag := setRight true ∘ setLeft 5

/-- Each update is verified against its own cell, and applied in the larger context. -/
theorem update_spec : Triple (leftC 0 * rightC false) update (leftC 5 * rightC true) :=
  ((triple_condSet leftP_wf (idLens Tag) 0 5).apply (R := leftC 5 * rightC false)
      (by sep_solve)).seq
    ((triple_condSet rightP_wf (idLens Tag) false true).apply (by sep_solve))

/-- At the end, the postcondition resolves the case: the value is the new number or the new
boolean, whichever it was. -/
theorem update_resolves {s : Tag} (hs : s ∈ embed (leftC 0 * rightC false)) :
    update s = .inl 5 ∨ update s = .inr true := by
  obtain ⟨hl, hr⟩ := embed_mul_subset _ _ (update_spec.sound hs)
  rw [embed_cpt] at hl hr
  cases h : update s with
  | inl n => exact .inl (congrArg _ (hl n (by simp [h, idLens, leftP, Prism.preview])))
  | inr b => exact .inr (congrArg _ (hr b (by simp [h, idLens, rightP, Prism.preview])))

end Showcase.SepLogic
