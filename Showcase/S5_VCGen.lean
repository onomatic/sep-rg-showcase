import RGAlgebra
import SepRG
import Showcase.S4_Programs

/-!
# 5. `rg_vcgen` against Lean's own `vcgen`

Lean ships a verification-condition generator for monadic programs: `vcgen` (the successor of
`mvcgen`, experimental in this toolchain, over the program logic `Std.WP`). Given a Hoare triple `⦃P⦄ prog ⦃Q⦄` for a program in
a monad with a weakest-precondition interpretation (`StateM`, `ExceptT`, `ReaderT`, `OptionT`,
…), it computes the weakest precondition backwards through the program, using invariants for
loops and registered specifications (`@[spec]`) for calls, and leaves the conditions to `grind`.

`rg_vcgen` does the same job for programs in `Comp`, and this file makes the case that it does
everything `vcgen` does, and more.

1. **The same programs, the same claims.** Each program below is written once, generic over
   Lean's own monad classes (`MonadStateOf`, `MonadExceptOf`), and proved twice: by `vcgen` in
   `StateM`, and by `rg_vcgen` in `Comp`, with the rely saying nobody else acts. Straight-line
   code, `for` loops with invariants, and exceptions.
2. **What `vcgen` cannot say.** In `Comp` the state is shared. The same loop is proved while
   other threads act on the counter; a racy version of it is caught, by its guarantee; and two
   threads in parallel are proved one at a time and run in `IO`.

| | `vcgen` | `rg_vcgen` |
| --- | --- | --- |
| Hoare triples | `⦃P⦄ x ⦃Q⦄` | `RGTriple`, and relational specifications `x ≤ Comp.spec …` |
| postconditions | of the final state; the initial one through a ghost variable (`s = n`) | relations between initial and final states |
| `StateT`, `ReaderT`, `ExceptT`, `OptionT` | yes | yes, over `Comp` |
| other monads | by a `WP` instance | by a monad morphism into `Comp` (`RGInterp`, §4) |
| deeply embedded languages | by a `WP` instance for the syntax | by a meaning in `Comp`, by structural recursion; unknown parts by hypotheses |
| `if`, `match`, early `return` | yes | yes |
| `for` loops | invariant over the elements consumed | specification of the rest of the loop |
| `while` / `repeat` | invariant and variant | specification and variant, or partial correctness without one |
| specifications of calls | `@[spec]` | `@[rg_spec]`, or a hypothesis |
| other threads acting meanwhile | no | the rely |
| what a thread may do to others | no | the guarantee |
| parallel composition | no | the rely-guarantee rule, a thread at a time |
| atomicity | the whole program is one step | each operation is its own step |

Where `vcgen` is ahead: it is part of Lean, more widely used, and has a larger library of
specifications for the standard library's operations; and its assertions can be chosen for each
kind of program (an environment and a state, say), where `rg_vcgen`'s are always relations on one
state type. `rg_vcgen` is a research prototype; its conditions are about relations, so a
specification that mentions the initial state needs no ghost variable.

The two are compatible: programs under a rely can be given to `vcgen` itself
(`RGAlgebra.StdWP`, a prototype), the rely and guarantee fixed by the program's type and the
primitives' triples being `rg_vcgen`'s rules, and its tests prove this file's examples with
`vcgen` and `grind`, parallel threads included. The rely-guarantee reasoning stays in the
algebra; `vcgen` only sequences it.
-/

universe u

namespace Showcase.VCGen

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Std.WP Showcase.Programs

set_option experimental.vcgen true

/-! ## 1. The same programs, the same claims

Each program is written once, against Lean's own classes, and so runs in `StateM` as it is. -/

/-- Straight-line code. -/
def addFour {m : Type → Type} [Monad m] [MonadStateOf ℕ m] : m Unit := do
  modify (· + 2)
  modify (· + 2)

/-- A `for` loop. -/
def addTwos {m : Type → Type} [Monad m] [MonadStateOf ℕ m] (k : ℕ) : m Unit := do
  for _ in [0:k] do
    modify (· + 2)

/-- Exceptions: a withdrawal fails, leaving the balance, when it is too large. -/
def withdraw {m : Type → Type} [Monad m] [MonadStateOf ℕ m] [MonadExceptOf String m]
    (amt : ℕ) : m Unit := do
  let b ← get
  if b < amt then throw "insufficient funds"
  set (b - amt)

/-- info: (6, 6) -/
#guard_msgs in
#eval (((addTwos 3 : StateM ℕ Unit).run 0).2, ((withdraw 4 : ExceptT String (StateM ℕ) Unit).run.run 10).2)

/-! ### By `vcgen`, in `StateM`

The initial state is named by a ghost variable `n`, fixed by the precondition. -/

example (n : ℕ) : ⦃ fun s => s = n ⦄ (addFour : StateM ℕ Unit) ⦃ fun _ s => s = n + 4 ⦄ := by
  vcgen [addFour] with finish

example (n k : ℕ) :
    ⦃ fun s => s = n ⦄ (addTwos k : StateM ℕ Unit) ⦃ fun _ s => s = n + 2 * k ⦄ := by
  vcgen [addTwos] invariants
    · fun pref _ _ s => s = n + 2 * pref.length
  with finish

example (n amt : ℕ) : ⦃ fun s => s = n ⦄ (withdraw amt : ExceptT String (StateM ℕ) Unit)
    ⦃ fun _ s => amt ≤ n ∧ s = n - amt; estack⟨fun _ s => n < amt ∧ s = n⟩ ⦄ := by
  vcgen [withdraw] with finish

/-! ### By `rg_vcgen`, in `Comp`

The same programs, at `Comp`, where each state operation is one atomic step on a shared counter
(the instance of §4). Specified `atspec q`, that is `alone ⋒ tspec q`, under the rely `alone`
that nobody else changes the state, the claims are those above: the postcondition
`q` relates the initial state to the final one directly, so no ghost variable is needed. -/

section SameClaims

variable {C : Type} [RelyGuaranteeAlgebra C] [Tests C (Set ℕ)] [SyncSteps C ℕ]

example : (addFour : Comp C Unit) ≤
    Comp.spec fun _ => atspec {x | x.2 = x.1 + 4} := by
  rg_vcgen with grind

example (k : ℕ) : (addTwos k : Comp C Unit) ≤
    Comp.spec fun _ => atspec {x | x.2 = x.1 + 2 * k} := by
  rg_vcgen [fun suf _ _ => atspec {x | x.2 = x.1 + 2 * suf.length}]
    with grind

/-- An exception is a result, matched on by the postcondition. -/
example (amt : ℕ) : ((withdraw amt : ExceptT String (Comp C) Unit).run : Comp C _) ≤
    Comp.spec fun r => atspec
      (match r with
        | .ok _ => {x | amt ≤ x.1 ∧ x.2 = x.1 - amt}
        | .error _ => {x | x.1 < amt ∧ x.2 = x.1}) := by
  rg_vcgen with grind

end SameClaims

/-! ## 2. What `vcgen` cannot say

### Other threads acting meanwhile

The counter is shared. Other threads may only increase it: that is the rely, `up`. The loop
promises the same of itself: that is its guarantee. Then each `+ 2` still lands, and the counter
ends at least `2 * k` higher. In `StateM` this claim cannot even be stated: there is nobody
else. -/

section Interference

variable {C : Type} [RelyGuaranteeAlgebra C] [Tests C (Set ℕ)] [SyncSteps C ℕ]

/-- The counter only goes up. -/
def up : Set (ℕ × ℕ) := {x | x.1 ≤ x.2}

@[grind =] theorem mem_up {x : ℕ × ℕ} : x ∈ up ↔ x.1 ≤ x.2 := Iff.rfl

instance : SetRel.IsRefl up := ⟨fun a => le_refl a⟩
instance : SetRel.IsTrans up := ⟨fun a b c (h₁ : a ≤ b) (h₂ : b ≤ c) => h₁.trans h₂⟩

/-- The same loop, while others increase the counter. -/
example (k : ℕ) : (addTwos k : Comp C Unit) ≤
    Comp.spec fun _ => rgt up up {x | x.1 + 2 * k ≤ x.2} := by
  rg_vcgen [fun suf _ _ => rgt up up {x | x.1 + 2 * suf.length ≤ x.2}] with grind

/-! ### A race, caught by the guarantee

Written as a read and then a write, the loop computes the same in `StateM`, and `vcgen` proves
the same triple of it. In `Comp` the read and the write are separate steps, and another thread
may increase the counter between them; the write then lowers it, losing that update. The loop
still ends `2 * k` higher than it started, but it no longer keeps to the guarantee `up`: asked
for it, `rg_vcgen` leaves the condition `Set.diagonal ℕ ∪ {x | x.2 = v + 2} ⊆ up`, for the value
`v` read, which is false. It is proved only with the guarantee `Set.univ`, and so cannot run
beside a thread that relies on the counter going up. -/

def addTwosRacy {m : Type → Type} [Monad m] [MonadStateOf ℕ m] (k : ℕ) : m Unit := do
  for _ in [0:k] do
    let v ← get
    set (v + 2)

example (n k : ℕ) :
    ⦃ fun s => s = n ⦄ (addTwosRacy k : StateM ℕ Unit) ⦃ fun _ s => s = n + 2 * k ⦄ := by
  vcgen [addTwosRacy] invariants
    · fun pref _ _ s => s = n + 2 * pref.length
  with finish

/-- The condition the guarantee `up` would need: false, since from `5` the write of `0 + 2`
goes down. -/
example : ¬ (Set.diagonal ℕ ∪ {x | x.2 = 0 + 2} ⊆ up) := fun h =>
  absurd (mem_up.mp (h (a := (5, 2)) (Or.inr rfl))) (by decide)

example (k : ℕ) : (addTwosRacy k : Comp C Unit) ≤
    Comp.spec fun _ => rgt up Set.univ {x | x.1 + 2 * k ≤ x.2} := by
  rg_vcgen [fun suf _ _ => rgt up Set.univ {x | x.1 + 2 * suf.length ≤ x.2}] with grind

end Interference

/-! ### Two threads in parallel, each owning its counter -/

section Parallel

open SepRG (lensMoves funLens mem_lensMoves_funLens)

/-- A counter per thread. -/
abbrev W := Bool → ℕ

def bump {m : Type → Type u} [Monad m] [MonadWorld W m] (j : Bool) : m Unit :=
  MonadWorld.atomic fun s => ((), Function.update s j (s j + 1))

def both {m : Type → Type u} [Monad m] [MonadWorld W m] : m Unit := do
  let _ ← MonadWorld.par (bump false) (bump true)
  pure ()

/-- Thread `j` owns its counter, and only increases it. -/
abbrev G (j : Bool) : Set (W × W) := lensMoves (funLens j) (· ≤ ·)

/-- Thread `j` relies on the other owning its own. -/
abbrev R (j : Bool) : Set (W × W) := G (!j)

theorem mem_G {j : Bool} {x : W × W} : x ∈ G j ↔ x.1 j ≤ x.2 j ∧ x.2 (!j) = x.1 (!j) := by
  rw [G, mem_lensMoves_funLens]
  cases j <;> simp

theorem mem_R {j : Bool} {x : W × W} : x ∈ R j ↔ x.1 (!j) ≤ x.2 (!j) ∧ x.2 j = x.1 j := by
  rw [R, mem_G, Bool.not_not]

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set W)] [SyncSteps C W]
  [InfiniteSync C W]

omit [InfiniteSync C W] in
/-- A thread bumps its own counter, whatever the other does. -/
@[rg_spec]
theorem bump_le (j : Bool) :
    (bump j : Comp C Unit) ≤ Comp.spec fun _ => rgt (R j) (G j) {x | x.2 j = x.1 j + 1} := by
  rg_vcgen
  case guar =>
    rintro ⟨a, b⟩ (h | h) <;> rw [mem_G]
    · obtain rfl : a = b := h
      simp
    · obtain rfl : b = Function.update a j (a j + 1) := h
      cases j <;> simp
  case vc =>
    rintro s a y ⟨-, y₂, ⟨y₁, h₁, h⟩, h₂⟩
    obtain rfl : Function.update y₁ j (y₁ j + 1) = y₂ := (Prod.mk.inj h).2
    simp only [mem_R] at h₁ h₂
    rw [h₂.2, Function.update_self, h₁.2]

/-- In parallel, both counters go up by one: `rg_vcgen` applies the rely-guarantee rule, using
each thread's specification. -/
theorem both_le :
    (both : Comp C Unit) ≤ Comp.spec fun _ => atspec
      {x | x.2 false = x.1 false + 1 ∧ x.2 true = x.1 true + 1} := by
  rg_vcgen
  exact fun _ _ h => h

/-- info: 1 1 -/
#guard_msgs in
#eval show IO Unit from do
  let ((), s) ← (both : WorldIO W Unit).run fun _ => 0
  IO.println s!"{s false} {s true}"

end Parallel

end Showcase.VCGen
