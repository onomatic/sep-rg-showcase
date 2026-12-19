import RGAlgebra
import SepRG
import Showcase.S1_SepLogic

/-!
# 4. Ordinary monadic Lean code, with a rely-guarantee semantics

Programs are ordinary monadic Lean code, and get their meaning in the algebra automatically,
because their monad reduces to commands. They need not be written with the algebra in mind.

1. **The `Comp` monad.** A program returning `β` (`RGAlgebra.Comp C β`) is a command of the
   algebra for each value `b` it may return, its runs returning `b` (`.ret b`), and one for its runs
   that never return (`.div`). It is a lawful monad: programs read and write variables, branch, loop
   and fork threads as usual, and reduce mechanically to terms of the algebra: reads to tests,
   writes to steps, `bind` to `⨾`, loops to `iter`.
2. **Code in other monads.** Code written in `Option` is carried into `Comp` by a monad morphism
   (`RGAlgebra.RGInterp`): failure becomes abort. Code written for the state monad, using Lean's
   own `get` and `modify`, runs in `StateM` and is verified in `Comp`, where each state operation
   is one atomic step. Code in `OptionT` over such a monad keeps its short-circuiting.
3. **Specifications.** Programs are specified in separation logic (S1) and proved by `rg_vcgen`:
   variables, control flow, loops, and threads in parallel, owning lenses or the cases of a sum
   through prisms.

Talking to the outside world, reading input and writing files, is the subject of its own file
(S7), on the same footing: programs written against their interactions, given a meaning in
`Comp`.
-/

universe u

namespace Showcase.Programs

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Steps SepRG SepAlg Optics SepAlg.LensRes
  SepAlg.PointedResource

/-! ## 1. Programs in `Comp`: variables, control flow, threads -/

section CompPrograms

variable {α : Type} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

/-- `bind` is sequential composition of commands. -/
example (c d : C) : (do Comp.cmd c; Comp.cmd d : Comp C Unit) = Comp.cmd (c ⨾ d) :=
  Comp.cmd_bind_cmd c d

open Comp in
/-- Running two programs in parallel is the parallel composition of their runs: `⟦m⟧` is the
runs of `m` (`Comp.run`), and `m₁ ∥ m₂` is `Comp.par` with `Comp` open. -/
example {β γ : Type} (m₁ : Comp C β) (m₂ : Comp C γ) : ⟦m₁ ∥ m₂⟧ = ⟦m₁⟧ ∥ ⟦m₂⟧ :=
  Comp.run_par m₁ m₂

end CompPrograms

/-! ### Variables, reduced to commands

The state is opaque: a variable is any lawful lens onto part of it, and reading and writing go
through the lens (`load`, `store`, `storeWith`). A program says nothing about how the state is
laid out; it needs only lenses for the variables it uses.

A program reduces to commands mechanically: the runs returning `n` are a term of the algebra in
which

* a read of `x` becomes a test that `x` holds the value read, chosen among all values (`⨆`);
* a write becomes a step of the program, padded by steps of the environment (`pstep`, that is
  `idle ⨾ π r ⨾ idle`), since other threads may act around it;
* `bind` becomes `⨾`, and `if` on a value read becomes a case split under its test. -/

section Variables

variable {σ : Type} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set σ)] [SyncSteps C σ]

omit [Tests C (Set σ)] [SyncSteps C σ] in
/-- Reading, then continuing: the runs are those starting with each value, then continuing. -/
theorem read_bind_ret {α β γ : Type} [SeqTests C (Set α)] (f : α → β) (k : β → Comp C γ)
    (g : γ) : (Comp.read f >>= k).ret g = ⨆ b, τ {s | f s = b} ⨾ (k b).ret g :=
  bot_sup_eq _

/-- Add `x` into `y`, set `x` to zero, and return the new `y`. -/
noncomputable def moveInto (x y : LawfulLens σ ℕ) : Comp C ℕ := do
  let a ← load x
  let b ← load y
  store y (b + a)
  store x 0
  load y

/-- The runs of `moveInto` returning `n`, as a term of the algebra. -/
example (x y : LawfulLens σ ℕ) (n : ℕ) : (moveInto x y : Comp C ℕ).ret n =
    ⨆ a, τ {s | x.get s = a} ⨾ ⨆ b, τ {s | y.get s = b} ⨾
      (pstep (lensWrite y fun _ => b + a) ⨾ (pstep (lensWrite x fun _ => 0) ⨾ τ {s | y.get s = n})) := by
  simp only [moveInto, load, store, Comp.pstep, read_bind_ret, Comp.cmd_bind_ret]
  rfl

/-! ### Specifications in separation logic

**Reading the statements.** `Comp.RGTriple r g P m Q` is a rely-guarantee triple: run from a
state in `P`, while the environment's steps stay within the rely `r`, the program's steps stay
within the guarantee `g`, and on returning `v` it ends in a state of `Q v`. Here the rely is
`Set.diagonal σ`, the environment changes nothing, and the guarantee `Set.univ`, the program may
change anything. The pre- and postconditions are sets of states: `embed` of separation-logic
assertions (S1), where `x ↦ₐ a` says that the variable `x` holds `a`, `*` is the separating
conjunction, and `⌜φ⌝` a pure fact.

The other form, from §2 below on and in S5, is relational: `m ≤ Comp.spec fun v => rgt r g q` says
that every run of `m` returning `v` meets `rgt r g q` (S2): it relies on `r`, guarantees `g`, and
relates its start and end states by `q`. In a relation `{x | …}`, `x.1` is the state at the start
and `x.2` at the end. `atspec q` is `rgt (Set.diagonal σ) Set.univ q`, with no interference. A
triple is such a specification with its precondition a test in front, so the two forms are the
same algebra.

The specification of `moveInto` needs the two variables to be separate, and says so in separation
logic: `(x ↦ₐ a) * (y ↦ₐ b)`. Nothing about the lenses is assumed. It is not a new kind of
specification: it is a family of ordinary triples, one for each frame `R`, from
`(x ↦ₐ a) * (y ↦ₐ b) * R` to the postcondition beside the same `R`. `rg_vcgen` proves it, the
separating conjunction keeping track of what each write leaves alone. Under interference, the
member at `R` relies on the environment keeping `R` (`frameRely`, in `bump_sl` below). -/

theorem moveInto_sl (x y : LawfulLens σ ℕ) (a b : ℕ) :
    ∀ R, Comp.RGTriple (Set.diagonal σ) Set.univ (embed ((x ↦ₐ a) * (y ↦ₐ b) * R))
      (moveInto x y : Comp C ℕ) fun n => embed (⌜n = b + a⌝ * ((x ↦ₐ 0) * (y ↦ₐ (b + a))) * R) := by
  unfold moveInto
  rg_vcgen

/-- The precondition can hold: when updates of `x` and `y` commute, some state satisfies it.
(When they do not, `(x ↦ₐ a) * (y ↦ₐ b)` describes no state at all.) -/
example (x y : LawfulLens σ ℕ) (h : Independent x y) (a b : ℕ) (s₀ : σ) :
    ∃ s, s ∈ (embed ((x ↦ₐ a) * (y ↦ₐ b)) : Set σ) :=
  ⟨_, _, pt_sep_satisfiable h a b, s₀, rfl⟩

/-- The specification is a family of ordinary triples, one for each frame. At the empty frame:
from the states where `x` holds `a` and `y` holds `b`, separately, `moveInto` ends where `x` is
`0` and `y` is `b + a`. -/
example (x y : LawfulLens σ ℕ) (a b : ℕ) :
    Comp.RGTriple (Set.diagonal σ) Set.univ (embed ((x ↦ₐ a) * (y ↦ₐ b)))
      (moveInto x y : Comp C ℕ)
      fun n => embed (⌜n = b + a⌝ * ((x ↦ₐ 0) * (y ↦ₐ (b + a)))) := by
  simpa only [mul_one] using moveInto_sl (C := C) x y a b 1

/-! ### Control flow -/

/-- Decrement `x` if it is positive. -/
noncomputable def decIfPos (x : LawfulLens σ ℕ) : Comp C Unit := do
  let a ← load x
  if 0 < a then store x (a - 1)

/-- The conditional is a case split on the value read. -/
example (x : LawfulLens σ ℕ) : (decIfPos x : Comp C Unit).ret () =
    ⨆ a, τ {s | x.get s = a} ⨾ (if 0 < a then pstep (lensWrite x fun _ => a - 1) else nil) := by
  simp only [decIfPos, load, store, Comp.pstep, read_bind_ret]
  refine iSup_congr fun a => ?_
  split_ifs
  · rfl
  · simp [Comp.pure_ret, Comp.unit]

/-! ### Iteration

A loop is the ω-iteration `iter` of the algebra, over a matrix of programs indexed by what the
loop carries (`Comp.loop`); a `for` loop over a list unrolls into sequential composition. -/

/-- One iteration: stop at zero, otherwise count down and go on. -/
noncomputable def drainStep (x : LawfulLens σ ℕ) (_ : Unit) : Comp C (Unit ⊕ Unit) := do
  let a ← load x
  if a = 0 then pure (.inr ())
  else do
    store x (a - 1)
    pure (.inl ())

/-- Count `x` down to zero. -/
noncomputable def drain (x : LawfulLens σ ℕ) : Comp C Unit := Comp.loop (drainStep x) ()

/-- The loop is, by definition, the iteration of its body. -/
example (x : LawfulLens σ ℕ) :
    (drain x : Comp C Unit) = iter (Comp.body (drainStep x)) (.inl ()) >>= Comp.exits := rfl

/-- Move units from `x` to `y`, `k` times. -/
noncomputable def transfer (x y : LawfulLens σ ℕ) (k : ℕ) : Comp C Unit := do
  for _ in List.range k do
    let a ← load x
    if 0 < a then
      store x (a - 1)
      let b ← load y
      store y (b + 1)

/-- The total is kept: the invariant says so, of the separate variables. -/
example (x y : LawfulLens σ ℕ) (a b k : ℕ) :
    ∀ R, Comp.RGTriple (Set.diagonal σ) Set.univ (embed ((x ↦ₐ a) * (y ↦ₐ b) * R))
      (transfer x y k : Comp C Unit)
      fun _ => embed ((⨆ a', ⨆ b', ⌜a' + b' = a + b⌝ * ((x ↦ₐ a') * (y ↦ₐ b'))) * R) := by
  unfold transfer
  rg_vcgen [fun _ _ => ⨆ a', ⨆ b', ⌜a' + b' = a + b⌝ * ((x ↦ₐ a') * (y ↦ₐ b'))]

/-! ### Threads -/

/-- A thread bumping a variable it owns: it relies on the variable staying, and only increases
it. The rely `lensFixed x`: the environment leaves `x` alone. The guarantee
`lensMoves x (· ≤ ·)`: the thread's steps change only `x`, and only upwards. The member at a frame
`R` relies on the environment also keeping `R` (`frameRely`). `@[rg_spec]` registers this as the
specification `rg_vcgen` uses wherever the thread runs. -/
@[rg_spec]
theorem bump_sl (x : LawfulLens σ ℕ) (n : ℕ) :
    ∀ R, Comp.RGTriple (frameRely (lensFixed x) R) (lensMoves x (· ≤ ·)) (embed ((x ↦ₐ n) * R))
      (storeWith x (· + 1) : Comp C Unit) fun _ => embed ((x ↦ₐ (n + 1)) * R) := by
  rg_vcgen

/-- Two threads, each bumping its own variable. Each relies on its variable staying; the
other's moves keep it, being within the other's footprint, which the precondition separates from
this one's. Nothing about the lenses is assumed: where their updates do not commute, the
precondition describes no state. -/
example [InfiniteSync C σ] (x y : LawfulLens σ ℕ) (a b : ℕ) :
    ∀ R, Comp.RGTriple (Set.diagonal σ) Set.univ (embed ((x ↦ₐ a) * (y ↦ₐ b) * R))
      (do let _ ← Comp.par (storeWith x (· + 1)) (storeWith y (· + 1))
          pure () : Comp C Unit) fun _ => embed ((x ↦ₐ (a + 1)) * (y ↦ₐ (b + 1)) * R) := by
  rg_vcgen

end Variables

/-! ### Threads through prisms

The tagged value of S1, a number or a boolean, with a points-to through a prism onto each case.
Two threads each set one case, in parallel. Each relies on the environment keeping its own
case's focus (`setterFixed`), and the other's write does: it is within the other case's
footprint, which the precondition separates from this one's. `rg_vcgen` proves it as it does for
variables, with no fact about the prisms: the same rules, for a points-to through any setter.
`load` and `store` are for lenses; a write through a prism is written as the step it is,
`Comp.pstep (setterWrite o f)`: one program step applying `f` to the focus, the environment
acting around it. -/

section Prisms

open Showcase.SepLogic (Tag asNum asBool)

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set Tag)] [SyncSteps C Tag]

/-- Setting the number, where the environment keeps it; a no-op if the value is a boolean. -/
@[rg_spec]
theorem setNum_sl (n m : ℕ) :
    ∀ R, Comp.RGTriple (frameRely (setterFixed asNum) R)
      (Set.diagonal Tag ∪ setterWrite asNum fun _ => m) (embed ((asNum ↦ₐ n) * R))
      (Comp.pstep (setterWrite asNum fun _ => m) : Comp C Unit)
      fun _ => embed ((asNum ↦ₐ m) * R) := by
  rg_vcgen

/-- Setting the boolean, where the environment keeps it; a no-op if the value is a number. -/
@[rg_spec]
theorem setBool_sl (b c : Bool) :
    ∀ R, Comp.RGTriple (frameRely (setterFixed asBool) R)
      (Set.diagonal Tag ∪ setterWrite asBool fun _ => c) (embed ((asBool ↦ₐ b) * R))
      (Comp.pstep (setterWrite asBool fun _ => c) : Comp C Unit)
      fun _ => embed ((asBool ↦ₐ c) * R) := by
  rg_vcgen

/-- Both cases set in parallel, from one state owned as a number and a boolean. -/
example [InfiniteSync C Tag] :
    ∀ R, Comp.RGTriple (Set.diagonal Tag) Set.univ
      (embed ((asNum ↦ₐ 0) * (asBool ↦ₐ false) * R))
      (do let _ ← Comp.par (Comp.pstep (setterWrite asNum fun _ => 5))
            (Comp.pstep (setterWrite asBool fun _ => true))
          pure () : Comp C Unit)
      fun _ => embed ((asNum ↦ₐ 5) * (asBool ↦ₐ true) * R) := by
  rg_vcgen

end Prisms

/-! ## 2. Code written in other monads

### `Option`, by a monad morphism

Code in `Option` knows nothing of programs. The monad morphism into `Comp` sends `some a` to
returning `a`, and `none` to abort: so a program built from it meets a specification only where
it cannot fail. -/

section OptionMorphism

variable {C : Type*} [RelyGuaranteeAlgebra C]

/-- Failure is abort. -/
noncomputable def optionInterp {α : Type} : Option α → Comp C α
  | none => ⊤
  | some a => pure a

noncomputable instance : RGInterp Option C where
  interp := optionInterp
  interp_pure _ := rfl
  interp_bind x f := by
    cases x with
    | none =>
      refine (Comp.ext ?_ fun g => ?_).symm
      · rw [Comp.bind_div]
        exact top_sup_eq _
      · rw [Comp.bind_ret]
        exact top_sup_eq _
    | some a => exact (pure_bind a fun a => optionInterp (f a)).symm

/-- Ordinary `Option` code: the mean of a list, failing on the empty list. -/
def mean (xs : List ℕ) : Option ℕ := if xs = [] then none else some (xs.sum / xs.length)

example : RGInterp.interp (C := C) (mean [2, 4]) = pure 3 := rfl

/-- Where it fails, its meaning is abort, which no useful specification allows. -/
example : RGInterp.interp (C := C) (mean []) = ⊤ := rfl

end OptionMorphism

/-! ### The state monad, through its operations

Code written for Lean's own state monad classes runs in `StateM`. In `Comp`, where other threads
may act between two operations, each state operation is one atomic step on the shared state. -/

/-- Ordinary state-monad code, using Lean's `get` and `modify`. -/
def tickTwice {m : Type → Type u} [Monad m] [MonadStateOf ℕ m] : m ℕ := do
  modify (· + 1)
  modify (· + 1)
  get

/-- info: 2 -/
#guard_msgs in
#eval (tickTwice : StateM ℕ ℕ).run' 0

section StateOps

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set ℕ)] [SyncSteps C ℕ]

/-- The state operations in `Comp`: atomic steps on the shared state. The lemmas marked
`@[rg_unfold]` below tell `rg_vcgen` what the operations are in `Comp`. -/
noncomputable instance : MonadStateOf ℕ (Comp C) where
  get := Comp.read id
  set n := Comp.atomic fun _ => ((), n)
  modifyGet f := Comp.atomic f

@[rg_unfold] theorem comp_get : (get : Comp C ℕ) = Comp.read id := rfl

@[rg_unfold] theorem comp_set (n : ℕ) :
    (set n : Comp C PUnit) = Comp.atomic fun _ => (PUnit.unit, n) := rfl

@[rg_unfold] theorem comp_modify (f : ℕ → ℕ) :
    (modify f : Comp C PUnit) = Comp.atomic fun n => (PUnit.unit, f n) := rfl

/-- And it is proved: with no interference, it returns two more than it started with. -/
example : (tickTwice : Comp C ℕ) ≤
    Comp.spec fun r => atspec {x | r = x.1 + 2 ∧ x.2 = r} := by
  unfold tickTwice
  rg_vcgen with grind

/-! ### `OptionT` over the state monad: short-circuiting, not abort

`Option` alone is carried into `Comp` with failure as abort. `OptionT` is different: it adds
failure *on top of* another monad, threading an `Option` through the results, so a failure skips
the rest and returns `none`. Over a monad that reduces to `Comp`, here one with Lean's state
operations, the code keeps those short-circuiting semantics: it reduces to a `Comp` program that
returns `none` where it failed, and nothing aborts. -/

/-- Decrement the counter and return its new value, failing (and leaving it) at zero. -/
def decOrFail {m : Type → Type u} [Monad m] [MonadStateOf ℕ m] : OptionT m ℕ := do
  let n ← (get : m ℕ)
  if n = 0 then failure
  (set (n - 1) : m PUnit)
  pure (n - 1)

/-- It runs, in `OptionT` over `StateM`: from `0` it fails, from `3` it returns `2`. -/
example : ((decOrFail : OptionT (StateM ℕ) ℕ).run.run' 0,
    (decOrFail : OptionT (StateM ℕ) ℕ).run.run' 3) = (none, some 2) := rfl

omit [Tests C (Set ℕ)] [SyncSteps C ℕ] in
/-- A lifted program succeeds with its result. -/
theorem optionT_run_monadLift {α : Type} (x : Comp C α) :
    (monadLift x : OptionT (Comp C) α).run = x >>= fun a => pure (some a) := rfl

/-- In `OptionT` over `Comp`, it is a `Comp` program: the failure is a branch returning `none`,
and the write after it is skipped. -/
theorem decOrFail_run : (decOrFail : OptionT (Comp C) ℕ).run =
    (do
      let n ← Comp.read id
      if n = 0 then pure none
      else do
        Comp.atomic fun _ => ((), n - 1)
        pure (some (n - 1)) : Comp C (Option ℕ)) := by
  simp only [decOrFail, liftM, OptionT.run_bind, Option.elimM, OptionT.run_failure,
    OptionT.run_pure, pure_bind, apply_ite OptionT.run, optionT_run_monadLift, comp_get, comp_set,
    bind_assoc, Option.elim_some, Option.elim_none]

/-- And it is proved as it is, `rg_vcgen` taking `OptionT` down to `Comp`: failing leaves the
counter at zero, and succeeding returns the decremented counter. -/
example : ((decOrFail : OptionT (Comp C) ℕ).run : Comp C (Option ℕ)) ≤
    Comp.spec fun r => atspec
      {p | (r = none → p.1 = 0 ∧ p.2 = 0) ∧ (∀ k, r = some k → p.1 = k + 1 ∧ p.2 = k)} := by
  rg_vcgen with grind

end StateOps

end Showcase.Programs
