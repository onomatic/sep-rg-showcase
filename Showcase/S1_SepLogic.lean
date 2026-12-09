import SepAlg.LensLogic
import SepAlg.Prism
import SepAlg.Ghost
import SepRG.SLSplit
import SepAlg.Tactic
import RGAlgebra.GrwIn

/-!
# 1. Separation logic for any state type, with no user input

Separation logic usually needs a resource algebra designed for the application: a way to split
the state into parts, and to own part of it (heaps with disjoint domains, fractional
permissions, cameras in Iris). Here none is designed. For **any** state type `σ`:

* the resources come from the state itself: a resource is the current state together with a
  footprint, a set of updates equal to its double commutant (the updates commuting with
  everything that commutes with it) (`SepAlg.closedResource σ`);
* two resources separate exactly when their updates commute, so separation *falls out* of
  commutation of updates rather than being encoded in the representation;
* assertions over any such resources form a quantale (`SepAlg.Assertion`), so the frame rule,
  sequencing and every connective's laws are proved once, for all state types.

The connectives are the usual ones: `P * Q`, separating conjunction; `P -∗ Q`, the magic wand;
`⌜φ⌝`, a pure fact. A triple `Triple P c Q` is about a function `c` on states, stated on
resources; `embed P` is the set of states that resources satisfying `P` describe, through which
a triple reads back on states (`Triple.sound`). The separation logic itself needs nothing from
the user: what the user supplies is a description of the resources of interest, a lens for
each part, and that description's soundness, the lens laws and which parts are independent.

A footprint can be given by a lens, and any lawful lens will do. So reasoning can be as
fine-grained as the updates allow, without changing how the state is represented: below, the
bits of a single natural number are separately owned, and a program setting two of them is
verified bit by bit, with no algebra of partial integers.

There is one points-to, `o ↦ₐ v`, for anything with an update of a focus (`SepAlg.Setter`):
lenses, and also prisms, "the contents, if the value is in this shape". Through prisms,
separation is between the alternatives of a sum, not between locations: the cases of one tagged
value are owned separately, on the same state, and updated one at a time, by the same rules as
the bits.

Fractional permissions, shares that split and recombine into the permission to write, are not
built in, and need not be: they are encoded on an extended state, holding a copy of the state
for each share. A share of an address is that address in some of the copies, so ownership is
per address; writing needs every copy, reading one. Assertions about the extended state come
back to the original one through `embed`, pulled back along the map copying a state everywhere:
there the shares agree on the value.

The tactics are generic too. `sep_solve` is two tactics that know nothing about separation logic:
`ac_cancel`, cancelling common factors of any monotone associative commutative operator, and
`residuate`, using any residuation adjunction (the wand, or Heyting implication).

What a proof mode does is done in the entailment itself, by lattice laws: big separating
conjunctions are `Finset.prod`, with Mathlib's lemmas and `gcongr`; `sep_pull` moves
existentials and pure facts into Lean; `sep_name` names the resources, so that `sep_mp h using
[x, y] as q` uses the wand named `h` on the resources named `x` and `y`; `grw_in` replaces a part
in place, in whichever direction its position asks for; and `sep_auto` searches with these laws.
Apart from `sep_pull`, none of this is particular to separation logic: S2 uses the same tactics
inside refinements between commands.
-/

namespace Showcase.SepLogic

open SepAlg SepAlg.LensRes Optics PointedResource
open SepRG (sliceLens isCompl_slice pt_split_slice)

/-! ### Entailments over any resource algebra

These hold for assertions over any partial commutative monoid of resources; below, the
resources are `closedResource σ`. `sep_cancel` is the cancelling half of `sep_solve` alone. -/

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

/-- Each local triple is applied in the larger context: `Triple.apply` weakens a triple's
pre- and postcondition by entailments (here the postcondition `R` of the first step, the second
step's precondition), and the side entailments are closed by `sep_solve`. -/
theorem prog_spec : Triple ((xL ↦ₐ 0) * (yL ↦ₐ 0)) prog ((xL ↦ₐ 1) * (yL ↦ₐ 2)) :=
  ((triple_set xL 0 1).apply (R := (xL ↦ₐ 1) * (yL ↦ₐ 0)) (by sep_solve)).seq
    ((triple_set yL 0 2).apply (by sep_solve))

/-! ### Bitwise separation on a single natural number

The state is one `ℕ`. Each bit is a lens; distinct bits are independent because flipping one
commutes with flipping another. That is the whole description of the resources, a lens per bit
and its soundness: no resource algebra for integers, no representation of partial ownership. -/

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

/-- And the triple is about the function on actual numbers. -/
example {n : ℕ} (hn : n ∈ embed ((bitL 0 ↦ₐ false) * (bitL 3 ↦ₐ false))) :
    setBits n ∈ embed ((bitL 0 ↦ₐ true) * (bitL 3 ↦ₐ true)) :=
  setBits_spec.sound hn

/-! ### Working inside an entailment

The goal `P ≤ Q` is the whole context: no proof mode holds the resources apart from it. Each
move below is a law of a complete lattice or a quantale, packaged as a tactic. -/

/-- A big separating conjunction is `Finset.prod`, a frame like any other: setting bit 0
leaves the bits of `s` as they are. -/
example (s : Finset ℕ) (v : ℕ → Bool) :
    Triple ((bitL 0 ↦ₐ false) * ∏ i ∈ s, (bitL i ↦ₐ v i)) (setTo (bitL 0) true)
      ((bitL 0 ↦ₐ true) * ∏ i ∈ s, (bitL i ↦ₐ v i)) :=
  (triple_set (bitL 0) false true).apply (by sep_solve)

/-- Assertions are an ordered commutative monoid, so `gcongr` goes through a big conjunction,
conjunct by conjunct. -/
example (s : Finset ℕ) (P : ℕ → Assertion (closedResource ℕ))
    (h : ∀ i ∈ s, (bitL i ↦ₐ true) ≤ P i) :
    ∏ i ∈ s, (bitL i ↦ₐ true) ≤ ∏ i ∈ s, P i := by
  gcongr with i hi
  exact h i hi

/-- An existential and a pure fact among the resources become a variable and a hypothesis in
Lean (`sep_pull b hb`), as Iris's `iDestruct … as (b) "[% H]"` does. -/
example (R : Assertion (closedResource ℕ)) :
    (⨆ b, (bitL 0 ↦ₐ b) * ⌜b = true⌝) * R ≤ (bitL 0 ↦ₐ true) * R := by
  sep_pull b hb
  subst hb
  exact le_rfl

/-- Named resources: the goal reads as a context, and the wand named `h` is used on the
resources named `x` and `y`, its conclusion named `q`, as Iris's
`iDestruct ("h" with "[x y]") as "q"` does. A name changes nothing proved: `x ∷ A` is `A`. -/
example (Q R : Assertion (closedResource St)) :
    (xL ↦ₐ 1) * R * (yL ↦ₐ 2) * ((xL ↦ₐ 1) * (yL ↦ₐ 2) -∗ Q) ≤ Q * R := by
  sep_name x r y h
  -- x ∷ (xL ↦ₐ 1) * r ∷ R * y ∷ (yL ↦ₐ 2) * h ∷ ((xL ↦ₐ 1) * (yL ↦ₐ 2) -∗ Q) ≤ Q * R
  sep_mp h using [x, y] as q
  -- q ∷ Q * r ∷ R ≤ Q * R
  sep_solve

/-- Replacing a part in place. Left of a wand the position is antitone, so replacing `xL ↦ₐ 1`
by `P` asks for `P ≤ xL ↦ₐ 1`, found from the registered monotonicity of `∗` and `-∗`. -/
example (P Q R S : Assertion (closedResource St)) (h : P ≤ (xL ↦ₐ 1))
    (k : (P -∗ Q) * R ≤ S) : ((xL ↦ₐ 1) -∗ Q) * R ≤ S := by
  grw_in (xL ↦ₐ 1) => P
  · exact k
  · exact h

/-- Search, with only these laws: a wand used, and a frame cancelled. -/
example (Q : Assertion (closedResource ℕ)) :
    (bitL 0 ↦ₐ true) * (bitL 3 ↦ₐ false) * ((bitL 0 ↦ₐ true) -∗ Q) ≤
      Q * (bitL 3 ↦ₐ false) := by
  sep_auto

/-- An existential on the right, its witness found by unification and its pure fact proved. -/
example : (bitL 0 ↦ₐ true) * (bitL 3 ↦ₐ false) ≤
    (⨆ b, (bitL 0 ↦ₐ b) * ⌜b = true⌝) * (bitL 3 ↦ₐ false) := by
  sep_auto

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

/-- The number, if it is one. A prism's `matchS` returns the focus if the value is in its shape,
and gives the value back otherwise. -/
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

/-! ### Fractional permissions, per address

A resource may own fewer updates than a location's: owning only "set it to `v`" says that the
location is `v` and lets nothing else change it, and two such resources separate. But such a
resource can be duplicated (`P = P * P`), so there is no telling when all of them have been
collected back into the permission to write. Counting is encoded
by extending the state, for every location at once, here for a heap `Heap = ℕ → Bool`.

The extended state holds copies of the heap, one for each share: `Shared = ℕ → Heap`, and a
heap is extended by copying it everywhere (`extH`). A share is a set `S` of copy indices, and
owning share `S` of address `x` is owning `x` in the copies in `S`: the lens `share x S`, the
column of `x` across the copies (`column x`) restricted to `S` (`sliceLens`). So ownership is per
address: different addresses' shares separate whatever the shares (`shares_independent`), and
one address's shares split and join as slices do, the whole being every copy
(`full_split`). A share splits again, as a function-valued lens of its own (the last example):
there is no least share.

Writing `x` writes it in every copy (`writeAll`), keeping an extension one (`extH_update`). It
needs the full permission (`write_triple`); a share short of the whole cannot do it
(`share_no_triple`). Any share reads `x` (`read_share`). The resources, footprints and triples
live on the extended state; statements about the heap come back through `embed`, pulled back
along `extH` (`write_spec`), where shares agree on the value (`shares_agree`). -/

section Fractions

/-- A heap: a boolean at each address. -/
abbrev Heap := ℕ → Bool

/-- The extended state: copies of the heap, one for each share. -/
abbrev Shared := ℕ → Heap

/-- A heap, extended: every copy is it. -/
def extH (h : Heap) : Shared := fun _ => h

/-- Address `x` in every copy: a column of the extended state. -/
def column (x : ℕ) : LawfulLens Shared (ℕ → Bool) where
  get t i := t i x
  set t f i := Function.update (t i) x (f i)
  get_set _ _ := funext fun _ => Function.update_self ..
  set_get t := funext fun i => Function.update_eq_self x (t i)
  set_set _ _ _ := funext fun _ => Function.update_idem ..

/-- Share `S` of address `x`: its copies in `S`. -/
noncomputable def share (x : ℕ) (S : Set ℕ) : LawfulLens Shared (S → Bool) :=
  lensComp (column x) (sliceLens S)

/-- Owning share `S` of address `x`, which holds `v`. -/
noncomputable abbrev owns (x : ℕ) (S : Set ℕ) (v : Bool) : Assertion (closedResource Shared) :=
  share x S ↦ₐ fun _ => v

/-- Owning all of address `x`, which holds `v`: the permission to write. -/
abbrev full (x : ℕ) (v : Bool) : Assertion (closedResource Shared) := column x ↦ₐ fun _ => v

/-- The full permission is any share beside the rest. -/
theorem full_split (x : ℕ) (S : Set ℕ) (v : Bool) : full x v = owns x S v * owns x Sᶜ v :=
  pt_split_slice (column x) S _

/-- Columns at different addresses are independent. -/
theorem column_independent {x y : ℕ} (h : x ≠ y) : Independent (column x) (column y) :=
  fun f g t => funext fun i => by
    simp [Lens.over, column, Function.update_of_ne h, Function.update_of_ne (Ne.symm h),
      Function.update_comm h]

/-- So shares at different addresses separate, whatever the shares. -/
theorem shares_independent {x y : ℕ} (h : x ≠ y) (S T : Set ℕ) :
    Independent (share x S) (share y T) :=
  fun f g => column_independent h ((sliceLens S).over f) ((sliceLens T).over g)

/-- Writing address `x`, extended: in every copy. -/
def writeAll (x : ℕ) (w : Bool) : Shared → Shared := setTo (column x) fun _ => w

/-- Writing every copy keeps a heap's extension one: the heap written, extended. -/
theorem extH_update (h : Heap) (x : ℕ) (w : Bool) :
    extH (Function.update h x w) = writeAll x w (extH h) := rfl

/-- Writing needs the full permission. -/
theorem write_triple (x : ℕ) (v w : Bool) : Triple (full x v) (writeAll x w) (full x w) :=
  triple_set (column x) _ _

/-- A share short of the whole cannot write: writing every copy is not in its footprint
(`basis`, the updates the share may make). Writing the rest of the copies commutes with
everything the share may do, but not with writing every copy; the heap `h` only gives a state
to see it at. -/
theorem share_cannot_write {x j : ℕ} {S : Set ℕ} (hj : j ∉ S) (w : Bool) (h : Heap) :
    writeAll x w ∉ (basis (share x S)).carrier := by
  intro hw
  have hind : Independent (share x S) (share x Sᶜ) :=
    SepAlg.Independent.lensComp (isCompl_slice S).indep (column x)
  have hg : setTo (share x Sᶜ) (fun _ => !w) ∈
      (commuteRel Shared).polar (footprint (share x S)) :=
    SymmRel.mem_polar.mpr fun _ ⟨g, hg⟩ => hg ▸ hind g _
  have hc : Function.Commute (setTo (share x Sᶜ) (fun _ => !w)) (writeAll x w) :=
    SymmRel.mem_polar.mp hw _ hg
  have := congrFun (congrFun (hc (extH h)) j) x
  simp [setTo_lens, writeAll, share, column, lensComp, Lens.comp, sliceLens, hj] at this

/-- So no triple writes from a share short of the whole. -/
theorem share_no_triple {x j : ℕ} {S : Set ℕ} (hj : j ∉ S) (v w : Bool)
    (Q : Assertion (closedResource Shared)) : ¬ Triple (owns x S v) (writeAll x w) Q :=
  fun ht => share_cannot_write hj w (fun _ => v) (ht _ rfl).1

/-- A share reads the address. -/
theorem read_share {h : Heap} {x : ℕ} {S : Set ℕ} {v : Bool} {R} (i : S)
    (hs : extH h ∈ embed (owns x S v * R)) : h x = v := by
  have h' := (embed_mul_subset _ _ hs).1
  rw [embed_pt] at h'
  exact congrFun h' i

/-- Back on the heap: from the full permission at `x`, beside anything, writing `w` there ends
with it, beside the same. -/
theorem write_spec {h : Heap} {x : ℕ} {v w : Bool} {R : Assertion (closedResource Shared)}
    (hs : extH h ∈ embed (full x v * R)) : extH (Function.update h x w) ∈ embed (full x w * R) := by
  rw [extH_update]
  exact (write_triple x v w).frame.sound hs

/-- Pulled back to the heap, shares agree on the value. -/
theorem shares_agree {h : Heap} {x : ℕ} {S T : Set ℕ} {v v' : Bool} (i : S) (j : T)
    (hs : extH h ∈ embed (owns x S v * owns x T v')) : v = v' :=
  (read_share i hs).symm.trans (read_share j (by rwa [sep_comm] at hs))

/-- The even copies. -/
def evens : Set ℕ := {i | i % 2 = 0}

/-- Two readers of address 0, the even and the odd copies, beside a writer of address 1: the
writer writes, and the readers are its frame. -/
example : Triple (owns 0 evens true * owns 0 evensᶜ true * full 1 false) (writeAll 1 true)
    (owns 0 evens true * owns 0 evensᶜ true * full 1 true) :=
  (write_triple 1 false true).apply (by sep_solve)

/-- The readers recombine, and then may write. -/
example : Triple (owns 0 evens true * owns 0 evensᶜ true) (writeAll 0 false) (full 0 false) := by
  rw [← full_split]
  exact write_triple 0 true false

/-- A share splits again, as a share of its own: the evens into the multiples of four and the
rest. -/
example (v : Bool) : owns 0 evens v =
    (lensComp (share 0 evens) (sliceLens (c := Bool) {i : evens | (i : ℕ) % 4 = 0}) ↦ₐ
        fun _ => v) *
      (lensComp (share 0 evens) (sliceLens (c := Bool) {i : evens | (i : ℕ) % 4 = 0}ᶜ) ↦ₐ
        fun _ => v) :=
  pt_split_slice (share 0 evens) _ _

end Fractions

end Showcase.SepLogic
