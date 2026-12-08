import RGAlgebra
import SepRG
import Showcase.S4_Programs

/-!
# 5. `rg_vcgen` against Lean's own `vcgen`

Lean ships a verification-condition generator for monadic programs: `vcgen` (the successor of
`mvcgen`, experimental in this toolchain, over the program logic `Std.WP`). Given a Hoare triple
`⦃P⦄ prog ⦃Q⦄` for a program in a monad with a weakest-precondition interpretation (`StateM`,
`ExceptT`, `ReaderT`, `OptionT`, …), it computes the weakest precondition backwards through the
program, using invariants for loops and registered specifications (`@[spec]`) for calls, and leaves
the conditions to `grind`.

`rg_vcgen` does the same job for programs in `Comp`, and this file makes the case that it does
everything `vcgen` does, and more.

1. **The same programs, the same claims.** Each program below is written once, generic over
   Lean's own monad classes (`MonadStateOf`, `MonadExceptOf`), and proved twice: by `vcgen` in
   `StateM`, and by `rg_vcgen` in `Comp`, with the rely saying nobody else acts. Straight-line
   code, `for` loops with invariants, and exceptions.
2. **What `vcgen` cannot say.** In `Comp` the state is shared. The same loop is proved while
   other threads act on the counter; a racy version of it is caught, by its guarantee; and two
   threads in parallel are proved one at a time and run in `IO`.
3. **Contracts and nondeterminism inside programs.** Dafny's `assert`, `assume`, `requires` and
   `ensures` written into a method, the contract as a program of its own that code refines, and
   nondeterministic choice (`if *`, `var k :| P k`): statements of the program, commands of the
   algebra, taken by `rg_vcgen` as any other.

| | `vcgen` | `rg_vcgen` |
| --- | --- | --- |
| Hoare triples | `⦃P⦄ x ⦃Q⦄` | `RGTriple`, and relational specifications `x ≤ Comp.spec …` |
| postconditions | of the final state; the initial one through a ghost variable (`s = n`) | relations between initial and final states |
| `StateT`, `ReaderT`, `ExceptT`, `OptionT` | yes | yes, over `Comp` |
| other monads | by a `WP` instance | by a monad morphism into `Comp` (`RGInterp`, S4) |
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
state type. And `rg_vcgen` is a research prototype.

The two are compatible: programs under a rely can be given to `vcgen` itself
(`RGAlgebra.StdWP`, a prototype), the rely and guarantee fixed by the program's type and the
primitives' triples being `rg_vcgen`'s rules; the main development's
`RGAlgebraTest/StdWP.lean` proves versions of this file's examples that way, with `vcgen` and
`grind`, parallel threads included. The rely-guarantee reasoning stays in the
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
(the instance of S4). Specified `atspec q`, that is `rgt (Set.diagonal ℕ) Set.univ q` (S4), or
`alone ⋒ tspec q`, under the rely `alone` that nobody else changes the state, the claims are
those above: the postcondition
`q` relates the initial state to the final one directly, so no ghost variable is needed. -/

section SameClaims

variable {C : Type} [RelyGuaranteeAlgebra C] [Tests C (Set ℕ)] [SyncSteps C ℕ]

example : (addFour : Comp C Unit) ≤
    Comp.spec fun _ => atspec {x | x.2 = x.1 + 4} := by
  rg_vcgen with grind

/-- A `for` loop takes the specification of the rest of the loop, `suf` being the iterations
still to go (`vcgen`'s invariant is over `pref`, those done). -/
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
`v` read, which is false (below). It is proved here with the guarantee `Set.univ`, which
promises nothing, and so it cannot run beside a thread that relies on the counter going up. -/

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

/-! ### Two threads in parallel, each owning its counter

Written against `MonadWorld` (from the library): atomic steps on a shared state, and running two
programs in parallel; it runs in `IO` (`WorldIO`), and reduces to `Comp`. `funLens j` is the `j`th
entry of the state, and `lensMoves l rel` the steps changing only `l`'s focus, by `rel`. Here `R j`
is a rely, not a frame as in S4 and S8. `InfiniteSync` is what the parallel rule needs of the
algebra. -/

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
  rg_vcgen with rg_auto [mem_G, mem_R]

/-- In parallel, both counters go up by one: `rg_vcgen` applies the rely-guarantee rule, using
each thread's specification. -/
theorem both_le :
    (both : Comp C Unit) ≤ Comp.spec fun _ => atspec
      {x | x.2 false = x.1 false + 1 ∧ x.2 true = x.1 true + 1} := by
  rg_vcgen

/-- info: 1 1 -/
#guard_msgs in
#eval show IO Unit from do
  let ((), s) ← (both : WorldIO W Unit).run fun _ => 0
  IO.println s!"{s false} {s true}"

end Parallel

/-! ## 3. Contracts and nondeterminism inside programs

Dafny writes a method's contract into the method, and lets code state what must hold where it
stands, or what may be assumed, or choose a value nondeterministically. These are statements of
the program here too (`RGAlgebra.Contracts`), each a command of the algebra, so `rg_vcgen` takes
them as it takes any other:

* `Comp.assertion p`, Dafny's `assert`: it aborts where `p` fails, so proving the program meets
  a specification proves `p` there;
* `Comp.assume p`: the program goes on only where `p` holds;
* `Comp.method pre post body`, `requires` and `ensures` written into the method: `pre` asserted
  on entry, `post`, relating the entry state to the exit state (Dafny's `old`), on exit;
* `Comp.contract r g pre post`, the contract as a program of its own, a specification
  statement: code meets the contract by refining it, and a program may use the contract where
  the code is not yet written, or not looked at;
* `Comp.choice`, Dafny's `if *`, and `Comp.pick P`, Dafny's `var k :| P k`: every choice must
  meet the specification, and that a value to pick exists is asserted.

Specifying code by contracts written into it is a matter of taste; the specifications of §1 and
§2 are the same algebra without it. -/

section Contracts

variable {C : Type} [RelyGuaranteeAlgebra C] [Tests C (Set ℕ)] [SyncSteps C ℕ]

/-- An assertion between two steps: an obligation where it stands. -/
noncomputable def bumpChecked : Comp C Unit := do
  modify (· + 1)
  Comp.assertion {s : ℕ | 0 < s}
  modify (· + 1)

example : (bumpChecked : Comp C Unit) ≤ Comp.spec fun _ => atspec {x | x.2 = x.1 + 2} := by
  unfold bumpChecked
  rg_vcgen with grind

/-- An assumption: the runs from below ten are dropped, so what is left withdraws ten exactly.
That is its power, and its danger: the specification holds even from 5, where the assumption
leaves no run at all. -/
noncomputable def takeTen : Comp C Unit := do
  Comp.assume {s : ℕ | 10 ≤ s}
  modify (· - 10)

example : (takeTen : Comp C Unit) ≤ Comp.spec fun _ => atspec {x | x.2 + 10 = x.1} := by
  unfold takeTen
  rg_vcgen with grind

/-- A method with its contract written into it: `requires amt ≤ balance`, and
`ensures balance + amt = old balance`. -/
noncomputable def withdrawM (amt : ℕ) : Comp C Unit :=
  Comp.method {s | amt ≤ s} (fun _ => {x | x.2 + amt = x.1}) (modify (· - amt))

/-- Verified as Dafny verifies it: from a state meeting `requires`, no assertion fails, so in
particular `ensures` holds on exit. -/
example (amt : ℕ) : Comp.RGTriple (Set.diagonal ℕ) Set.univ {s | amt ≤ s}
    (withdrawM amt : Comp C Unit) fun _ => Set.univ := by
  unfold withdrawM
  rg_vcgen with grind

/-- The contract alone, as a program. -/
noncomputable abbrev withdrawContract (amt : ℕ) : Comp C Unit :=
  Comp.contract (Set.diagonal ℕ) Set.univ {s | amt ≤ s} fun _ => {x | x.2 + amt = x.1}

/-- The code refines its contract. -/
theorem withdraw_le (amt : ℕ) : (modify (· - amt) : Comp C Unit) ≤ withdrawContract amt := by
  rg_vcgen with grind

/-- A program written against the contract, the code not looked at: paying twice needs twice
the amount. -/
theorem payTwice_contract (amt : ℕ) :
    (do withdrawContract amt; withdrawContract amt : Comp C Unit) ≤
      Comp.contract (Set.diagonal ℕ) Set.univ {s | 2 * amt ≤ s}
        fun _ => {x | x.2 + 2 * amt = x.1} := by
  rg_vcgen with grind

/-- So the code does the same: substituting code for the contract it refines refines the
program. -/
example (amt : ℕ) :
    (do modify (· - amt); modify (· - amt) : Comp C Unit) ≤
      Comp.contract (Set.diagonal ℕ) Set.univ {s | 2 * amt ≤ s}
        fun _ => {x | x.2 + 2 * amt = x.1} :=
  (Comp.bind_mono (withdraw_le amt) fun _ => withdraw_le amt).trans (payTwice_contract amt)

/-- `if *`: both branches must meet the specification. -/
example : (Comp.choice (modify (· + 1)) (modify (· + 2)) : Comp C Unit) ≤
    Comp.spec fun _ => atspec {x | x.1 < x.2 ∧ x.2 ≤ x.1 + 2} := by
  rg_vcgen with grind

/-- `var k :| k ≤ balance ∧ k % 2 = 0`, then `balance := k`: rounding down to some even number,
any of them. -/
noncomputable def toSomeEven : Comp C Unit := do
  let k ← Comp.pick fun (s k : ℕ) => k ≤ s ∧ k % 2 = 0
  set k

example : (toSomeEven : Comp C Unit) ≤
    Comp.spec fun _ => atspec {x | x.2 ≤ x.1 ∧ x.2 % 2 = 0} := by
  unfold toSomeEven
  rg_vcgen with grind
  -- Left: that there is an even number to pick, as Dafny asks. Zero is one.
  exact fun s => ⟨⟨0, Nat.zero_le s, rfl⟩, by grind⟩

/-- Under interference an assertion is checked where it stands, after what others did: a value
read stays below the counter while others only increase it. -/
example : (do let n ← get; modify (· + 1); Comp.assertion {s | n < s} : Comp C Unit) ≤
    Comp.spec fun _ => rgt up up Set.univ := by
  rg_vcgen with grind

end Contracts

end Showcase.VCGen
