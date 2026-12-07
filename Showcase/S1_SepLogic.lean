import SepAlg.LensLogic
import SepAlg.Prism
import SepAlg.Ghost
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

There is one points-to, `o ↦ₐ v`, for anything with an update of a focus (`SepAlg.Setter`):
lenses, and also prisms, "the contents, if the value is in this shape". Through prisms,
separation is between the alternatives of a sum, not between locations: the cases of one tagged
value are owned separately, on the same state, and updated one at a time, by the same rules as
the bits.

Permissions that count, halves that recombine into the permission to write, are not built in, and
need not be: they are encoded on an extended state. Any location gets a ghost copy of its value, and
a permission splits into two halves, the location and the copy. Writing updates both, so it needs
both; reading needs one. Assertions about the extended state come back to the original one through
`embed`, pulled back along the map taking a state to its extension: there the halves agree on the
value.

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
    simp only [toSetter_lens_over, Lens.over, bitL, testBit_setBit]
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

The state is one tagged value, a number or a boolean: exactly one case holds at a time. A
prism onto each case is a setter, so each case has a points-to: `asNum ↦ₐ n`, "if it is a
number, it is `n`", and `asBool ↦ₐ b`, "if it is a boolean, it is `b`".

An update through one prism is a no-op when the value is in the other case, so the two
setters' updates commute, and their points-to *separate*, on one and the same state. Their
separating conjunction owns a number and a boolean, a product, although the state holds only
one of them. The program updates each case in turn, with no test of which case holds, each
step verified against its own points-to alone, by the same rules as the bits above; the
postcondition then resolves which case it was. S4 updates the two cases in parallel, one thread
each. -/

abbrev Tag := ℕ ⊕ Bool

/-- The number, if it is one. -/
def numP : Prism Tag ℕ where
  matchS
    | .inl n => .inl n
    | .inr b => .inr (.inr b)
  build := .inl

/-- The boolean, if it is one. -/
def boolP : Prism Tag Bool where
  matchS
    | .inr b => .inl b
    | .inl n => .inr (.inl n)
  build := .inr

theorem numP_wf : numP.WellFormed :=
  ⟨fun _ => rfl, by rintro (_ | _) _ h <;> cases h; rfl, by rintro (_ | _) _ h <;> cases h; rfl⟩

theorem boolP_wf : boolP.WellFormed :=
  ⟨fun _ => rfl, by rintro (_ | _) _ h <;> cases h; rfl, by rintro (_ | _) _ h <;> cases h; rfl⟩

/-- Updates of the number, if it is one: otherwise nothing happens. -/
def asNum : Setter Tag ℕ := prismSetter numP_wf

/-- Updates of the boolean, if it is one. -/
def asBool : Setter Tag Bool := prismSetter boolP_wf

/-- The two cases are independent: updating one is a no-op in the other, so the updates
commute. -/
theorem cases_independent : Independent asNum asBool := fun _ _ s => by cases s <;> rfl

/-- So the precondition is not vacuous: one state, owned as a number and a boolean. -/
example : ∃ r, ((asNum ↦ₐ 0) * (asBool ↦ₐ false)) r :=
  ⟨_, pt_sep_satisfiable cases_independent 0 false⟩

/-- Update both cases, one at a time, without testing which one holds. -/
def update : Tag → Tag := setTo asBool true ∘ setTo asNum 5

/-- Each update is verified against its own points-to, and applied in the larger context. -/
theorem update_spec :
    Triple ((asNum ↦ₐ 0) * (asBool ↦ₐ false)) update ((asNum ↦ₐ 5) * (asBool ↦ₐ true)) :=
  ((triple_set asNum 0 5).apply (R := (asNum ↦ₐ 5) * (asBool ↦ₐ false)) (by sep_solve)).seq
    ((triple_set asBool false true).apply (by sep_solve))

/-- At the end, the postcondition resolves the case: the value is the new number or the new
boolean, whichever it was. -/
theorem update_resolves {s : Tag} (hs : s ∈ embed ((asNum ↦ₐ 0) * (asBool ↦ₐ false))) :
    update s = .inl 5 ∨ update s = .inr true := by
  obtain ⟨hl, hr⟩ := embed_mul_subset _ _ (update_spec.sound hs)
  rw [asNum, embed_pt_prism] at hl
  rw [asBool, embed_pt_prism] at hr
  cases h : update s with
  | inl n => exact .inl (congrArg _ (hl n (by simp [h, numP, Prism.preview])))
  | inr b => exact .inr (congrArg _ (hr b (by simp [h, boolP, Prism.preview])))

/-! ### Permissions, on an extended state

A resource may own fewer updates than a location's: owning only "set it to `v`" says that the
location is `v` and lets nothing else change it, and two such resources separate. But they
duplicate: together they own no more than one does, so they cannot be counted back into the
permission to write. Counting is encoded by extending the state. Any location of any state, a lens
`l : LawfulLens σ a`, gets a ghost copy of its value: the extended state is `σ × a`. A permission is
split into two halves, one owning the location itself (`half l`), the other its copy (`copyL`). The
two are independent, so the halves separate.

The extended states that matter are the original ones, the copy agreeing with the location:
`ext s = (s, l.get s)`. A program is taken to the extended state, written so that it keeps the copy agreeing:
a write of the location writes both, and so needs both halves (`write_triple`); one half's footprint
does not contain it, so no triple writes from one half (`half_no_triple`). A read needs one half: on
an extended state, either half's value is the location's (`read_half`, `read_copy`). The resources,
their footprints and the triples all live on the extended state; statements about the original state
come back through `embed`, pulled back along `ext`. That is where the halves agree on the value
(`halves_agree`), which on the extended state alone they need not (`halves_disagree`). Projecting
forward instead, forgetting the copy, gives a statement about the original program
(`write_erased`). -/

section Permissions

variable {σ a : Type} (l : LawfulLens σ a)

/-- The original state, in the extended one. -/
def stateL : LawfulLens (σ × a) σ where
  get := Prod.fst
  set p s := (s, p.2)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The ghost copy of the location's value. -/
def copyL : LawfulLens (σ × a) a where
  get := Prod.snd
  set p v := (p.1, v)
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- One half of the permission: the location itself, in the extended state. -/
def half : LawfulLens (σ × a) a := lensComp stateL l

/-- An original state, extended: the copy holds the location's value. -/
def ext (s : σ) : σ × a := (s, l.get s)

/-- Writing the location, on the extended state: both halves. -/
def writeBoth (w : a) : σ × a → σ × a := setTo (half l) w ∘ setTo copyL w

/-- Writing both halves keeps an extended state extended. -/
theorem ext_set (s : σ) (w : a) : ext l (l.set s w) = writeBoth l w (ext l s) :=
  Prod.ext rfl (l.get_set s w)

/-- The halves separate: updates of the location and of its copy commute. -/
theorem halves_independent : Independent (half l) (copyL (σ := σ)) := fun _ _ _ => rfl

/-- Writing needs both halves, and keeps them. -/
theorem write_triple (v w : a) :
    Triple ((half l ↦ₐ v) * (copyL ↦ₐ v)) (writeBoth l w) ((half l ↦ₐ w) * (copyL ↦ₐ w)) :=
  ((triple_set copyL v w).apply (R := (half l ↦ₐ v) * (copyL ↦ₐ w)) (by sep_solve)).seq
    ((triple_set (half l) v w).apply (by sep_solve))

/-- One half cannot write: setting the copy commutes with everything the location's half may
do, but not with writing both. -/
theorem half_cannot_write (s : σ) {u w : a} (hu : u ≠ w) :
    writeBoth l w ∉ (basis (half l)).carrier := by
  intro h
  have hg : setTo copyL u ∈ (commuteRel (σ × a)).polar (footprint (half l)) :=
    SymmRel.mem_polar.mpr fun _ ⟨_, hg⟩ => hg ▸ fun _ => rfl
  have hc : Function.Commute (setTo copyL u) (writeBoth l w) := SymmRel.mem_polar.mp h _ hg
  exact hu (congrArg Prod.snd (hc (s, w)))

/-- So no triple writes from one half alone, whatever it promises. -/
theorem half_no_triple (s : σ) {u v w : a} (hu : u ≠ w) (Q : Assertion (closedResource (σ × a))) :
    ¬ Triple (half l ↦ₐ v) (writeBoth l w) Q :=
  fun h => half_cannot_write l s hu (h _ rfl).1

/-- On an extended state, the location's half gives the location's value. -/
theorem read_half {s : σ} {v : a} {R : Assertion (closedResource (σ × a))}
    (hs : ext l s ∈ embed ((half l ↦ₐ v) * R)) : l.get s = v := by
  have h := (embed_mul_subset _ _ hs).1
  rw [embed_pt] at h
  exact h

/-- So does the copy's half. -/
theorem read_copy {s : σ} {v : a} {R : Assertion (closedResource (σ × a))}
    (hs : ext l s ∈ embed ((copyL ↦ₐ v) * R)) : l.get s = v := by
  have h := (embed_mul_subset _ _ hs).1
  rw [embed_pt] at h
  exact h

/-- Pulled back to the original state, the halves agree on the value. -/
theorem halves_agree {s : σ} {v v' : a} (hs : ext l s ∈ embed ((half l ↦ₐ v) * (copyL ↦ₐ v'))) :
    v = v' :=
  (read_half l hs).symm.trans (read_copy l (by rwa [sep_comm] at hs))

/-- On the extended state alone they need not: halves with different values hold together. -/
theorem halves_disagree (v v' : a) : ∃ r, ((half l ↦ₐ v) * (copyL (σ := σ) ↦ₐ v')) r :=
  ⟨_, pt_sep_satisfiable (halves_independent l) v v'⟩

/-- The original program meets the specification, pulled back: from a state where both halves
hold `v`, writing `w` ends where both hold `w`. -/
theorem write_spec {s : σ} {v w : a} (hs : ext l s ∈ embed ((half l ↦ₐ v) * (copyL ↦ₐ v))) :
    ext l (l.set s w) ∈ embed ((half l ↦ₐ w) * (copyL ↦ₐ w)) := by
  rw [ext_set]
  exact (write_triple l v w).sound hs

/-- Forgetting the copy instead: the write on the extended state implements the original
write, so the triple projects to the original state. -/
theorem write_erased {s : σ} {v w : a}
    (hs : s ∈ stateL.get '' embed ((half l ↦ₐ v) * (copyL (σ := σ) ↦ₐ v))) :
    l.set s w ∈ stateL.get '' embed ((half l ↦ₐ w) * (copyL (σ := σ) ↦ₐ w)) :=
  (write_triple l v w).erase (π := stateL) (c := fun s => l.set s w) (funext fun _ => rfl) hs

end Permissions

end Showcase.SepLogic
