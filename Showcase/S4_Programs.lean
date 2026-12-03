import RGAlgebra
import SepRG

/-!
# 4. Ordinary monadic Lean code, with a rely-guarantee semantics

Programs are ordinary monadic Lean code, and get their meaning in the algebra automatically,
because their monad reduces to commands. They need not be written with the algebra in mind.

1. **The `Comp` monad.** A program returning `β` is a pair of commands sorted by outcome: the runs
   returning each `b`, and the runs that never return (`RGAlgebra.Comp C β`). It is a lawful
   monad: programs read and write variables, branch, loop and fork threads as usual, and reduce mechanically to terms of the algebra: reads to tests, writes to steps,
   `bind` to `⨾`, loops to `iter`.
2. **Code in other monads.** Code written in `Option` is carried into `Comp` by a monad morphism
   (`RGAlgebra.RGInterp`): failure becomes abort. Code written for the state monad, using Lean's
   own `get` and `modify`, runs in `StateM` and is verified in `Comp`, where each state operation
   is one atomic step.
3. **Talking to the outside world.** Code that reads input and writes output is written against
   a free monad of those interactions. One interpretation runs it in `IO`, on standard input and
   output; a monad morphism into `Comp` gives it its semantics, on a model of the world in which
   the rest of the world is the environment of rely-guarantee. The same program term is run, and
   proved.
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

/-- Running two programs in parallel is the parallel composition of their runs. -/
example {β γ : Type} (m₁ : Comp C β) (m₂ : Comp C γ) : (Comp.par m₁ m₂).run = m₁.run ∥ m₂.run :=
  Comp.run_par m₁ m₂

end CompPrograms

/-! ### Variables, reduced to commands

The state is opaque: a variable is any lawful lens onto part of it, and reading and writing go
through the lens. A program says nothing about how the state is laid out; it needs only lenses
for the variables it uses.

A program reduces to commands mechanically: the runs returning `n` are a term of the algebra in
which

* a read of `x` becomes a test that `x` holds the value read, chosen among all values (`⨆`);
* a write becomes a step of the program, padded by steps of the environment (`pstep`, that is
  `idle ⨾ π r ⨾ idle`), since other threads may act around it;
* `bind` becomes `⨾`, and `if` on a value read becomes a case split under its test. -/

section Variables

variable {σ : Type} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set σ)] [SyncSteps C σ]

/-- Read a variable. -/
noncomputable def readV {a : Type} (x : LawfulLens σ a) : Comp C a := Comp.read x.get

/-- Write a variable. -/
noncomputable def writeV {a : Type} (x : LawfulLens σ a) (v : a) : Comp C Unit :=
  Comp.pstep (lensWrite x fun _ => v)

omit [Tests C (Set σ)] [SyncSteps C σ] in
/-- Reading, then continuing: the runs are those starting with each value, then continuing. -/
theorem read_bind_ret {α β γ : Type} [SeqTests C (Set α)] (f : α → β) (k : β → Comp C γ)
    (g : γ) : (Comp.read f >>= k).ret g = ⨆ b, τ {s | f s = b} ⨾ (k b).ret g :=
  bot_sup_eq _

/-- Add `x` into `y`, set `x` to zero, and return the new `y`. -/
noncomputable def moveInto (x y : LawfulLens σ ℕ) : Comp C ℕ := do
  let a ← readV x
  let b ← readV y
  writeV y (b + a)
  writeV x 0
  readV y

/-- The runs of `moveInto` returning `n`, as a term of the algebra. -/
example (x y : LawfulLens σ ℕ) (n : ℕ) : (moveInto x y : Comp C ℕ).ret n =
    ⨆ a, τ {s | x.get s = a} ⨾ ⨆ b, τ {s | y.get s = b} ⨾
      (pstep (lensWrite y fun _ => b + a) ⨾ (pstep (lensWrite x fun _ => 0) ⨾ τ {s | y.get s = n})) := by
  simp only [moveInto, readV, writeV, Comp.pstep, read_bind_ret, Comp.cmd_bind_ret]
  rfl

/-! ### Specifications in separation logic

The specification needs the two variables to be separate, and says so in separation logic:
`x ↦ a ∗ y ↦ b`. Nothing about the lenses is assumed. `sl_vcgen` proves it, the separating
conjunction keeping track of what each write leaves alone. -/

theorem moveInto_sl (x y : LawfulLens σ ℕ) (a b : ℕ) :
    SLTriple (Set.diagonal σ) Set.univ ((x ↦ₐ a) * (y ↦ₐ b)) (moveInto x y : Comp C ℕ)
      fun n => ⌜n = b + a⌝ * ((x ↦ₐ 0) * (y ↦ₐ (b + a))) := by
  unfold moveInto readV writeV
  sl_vcgen

/-- The precondition can hold: when updates of `x` and `y` commute, some state satisfies it.
(When they do not, `x ↦ a ∗ y ↦ b` describes no state at all.) -/
example (x y : LawfulLens σ ℕ) (h : Independent x y) (a b : ℕ) (s₀ : σ) :
    ∃ s, s ∈ (embed ((x ↦ₐ a) * (y ↦ₐ b)) : Set σ) :=
  ⟨_, _, pt_sep_satisfiable h a b, s₀, rfl⟩

/-- So it works as a precondition given by a test: from the states where `x` holds `a` and `y`
holds `b`, separately, `moveInto` ends where `x` is `0` and `y` is `a + b`. -/
example (x y : LawfulLens σ ℕ) (a b : ℕ) :
    Comp.RGTriple (Set.diagonal σ) Set.univ (embed ((x ↦ₐ a) * (y ↦ₐ b)))
      (moveInto x y : Comp C ℕ)
      fun n => embed (⌜n = b + a⌝ * ((x ↦ₐ 0) * (y ↦ₐ (b + a))) * 1) :=
  (moveInto_sl x y a b).rgTriple subset_rfl subset_rfl (stableFrame_of_subset_diagonal subset_rfl)
    (mul_one _).symm

/-! ### Control flow -/

/-- Decrement `x` if it is positive. -/
noncomputable def decIfPos (x : LawfulLens σ ℕ) : Comp C Unit := do
  let a ← readV x
  if 0 < a then writeV x (a - 1)

/-- The conditional is a case split on the value read. -/
example (x : LawfulLens σ ℕ) : (decIfPos x : Comp C Unit).ret () =
    ⨆ a, τ {s | x.get s = a} ⨾ (if 0 < a then pstep (lensWrite x fun _ => a - 1) else nil) := by
  simp only [decIfPos, readV, writeV, Comp.pstep, read_bind_ret]
  refine iSup_congr fun a => ?_
  split_ifs
  · rfl
  · simp [Comp.pure_ret, Comp.unit]

/-! ### Iteration

A loop is the ω-iteration `iter` of the algebra, over a matrix of programs indexed by what the
loop carries (`Comp.loop`); a `for` loop over a list unrolls into sequential composition. -/

/-- One iteration: stop at zero, otherwise count down and go on. -/
noncomputable def drainStep (x : LawfulLens σ ℕ) (_ : Unit) : Comp C (Unit ⊕ Unit) := do
  let a ← readV x
  if a = 0 then pure (.inr ())
  else do
    writeV x (a - 1)
    pure (.inl ())

/-- Count `x` down to zero. -/
noncomputable def drain (x : LawfulLens σ ℕ) : Comp C Unit := Comp.loop (drainStep x) ()

/-- The loop is, by definition, the iteration of its body. -/
example (x : LawfulLens σ ℕ) :
    (drain x : Comp C Unit) = iter (Comp.body (drainStep x)) (.inl ()) >>= Comp.exits := rfl

/-- Move units from `x` to `y`, `k` times. -/
noncomputable def transfer (x y : LawfulLens σ ℕ) (k : ℕ) : Comp C Unit := do
  for _ in List.range k do
    let a ← readV x
    if 0 < a then
      writeV x (a - 1)
      let b ← readV y
      writeV y (b + 1)

/-- The total is kept: the invariant says so, of the separate variables. -/
example (x y : LawfulLens σ ℕ) (a b k : ℕ) :
    SLTriple (Set.diagonal σ) Set.univ ((x ↦ₐ a) * (y ↦ₐ b)) (transfer x y k : Comp C Unit)
      fun _ => ⨆ a', ⨆ b', ⌜a' + b' = a + b⌝ * ((x ↦ₐ a') * (y ↦ₐ b')) := by
  unfold transfer readV writeV
  sl_vcgen [fun _ _ => ⨆ a', ⨆ b', ⌜a' + b' = a + b⌝ * ((x ↦ₐ a') * (y ↦ₐ b'))]

/-! ### Threads -/

/-- A thread bumping a variable it owns: it relies on the variable staying, and only increases
it. -/
@[rg_spec]
theorem bump_sl (x : LawfulLens σ ℕ) (n : ℕ) :
    SLTriple (lensFixed x) (lensMoves x (· ≤ ·)) (x ↦ₐ n)
      (Comp.pstep (lensWrite x (· + 1)) : Comp C Unit) fun _ => x ↦ₐ (n + 1) := by
  sl_vcgen

/-- Two threads, each bumping its own variable. Their rely conditions, that each thread's moves
leave the other's variable alone, are what independence of the lenses says. -/
example [InfiniteSync C σ] (x y : LawfulLens σ ℕ) (h : Independent x y) (a b : ℕ) :
    SLTriple (Set.diagonal σ) Set.univ ((x ↦ₐ a) * (y ↦ₐ b))
      (do let _ ← Comp.par (Comp.pstep (lensWrite x (· + 1))) (Comp.pstep (lensWrite y (· + 1)))
          pure () : Comp C Unit)
      fun _ => (x ↦ₐ (a + 1)) * (y ↦ₐ (b + 1)) := by
  sl_vcgen
  all_goals
    rintro ⟨s, t⟩ (hd | ⟨c, -, ht⟩)
    · obtain rfl : s = t := hrely hd
      rfl
    · dsimp only at ht
      subst ht
      first
        | exact (by simpa [Lens.over] using (congrArg x.get (h (fun _ => x.get s) (fun _ => c) s)).symm :
            x.get (y.set s c) = x.get s)
        | exact (by simpa [Lens.over] using congrArg y.get (h (fun _ => c) (fun _ => y.get s) s) :
            y.get (x.set s c) = y.get s)

end Variables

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

/-- The state operations in `Comp`: atomic steps on the shared state. -/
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
    Comp.spec fun r => rgt (Set.diagonal ℕ) Set.univ {x | r = x.1 + 2 ∧ x.2 = r} := by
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
example : ((decOrFail : OptionT (StateM ℕ) ℕ).run.run' 0, (decOrFail : OptionT (StateM ℕ) ℕ).run.run' 3) =
    (none, some 2) := rfl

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
    Comp.spec fun r => rgt (Set.diagonal ℕ) Set.univ
      {p | (r = none → p.1 = 0 ∧ p.2 = 0) ∧ (∀ k, r = some k → p.1 = k + 1 ∧ p.2 = k)} := by
  rg_vcgen with grind

end StateOps

/-! ## 3. Talking to the outside world

**The problem.** Real programs read input and write output, in `IO`. `IO`'s primitives are
opaque: Lean gives them no meaning, so there is no monad morphism from `IO` into `Comp`, and a
program written in `IO` cannot be verified as it stands.

**The approach.** Write the program against the *interactions* it has with the world, as data: a
free monad over a type of operations, here reading a line and writing a line. The code looks as
it would in `IO`. Each operation then gets two meanings:

* in `IO`, what it does: standard input and output;
* in `Comp`, the step it takes on a model of the world: a stream of input lines still to be read,
  and the trace of lines written so far.

Because the monad is free, each extends to the whole program, by structural recursion: one
interpretation runs it, the other gives it its semantics. Both start from the same term, so the
program that runs is the program that is proved.

| operation | in `IO` | in `Comp` |
| --- | --- | --- |
| `readLine` | the next line of standard input, without its newline; `""` at its end | one atomic step: take the first line of the input stream; `""` if there is none |
| `writeLine s` | print `s` on standard output | one atomic step: append `s` to the output trace |

What is trusted is this table: that each operation's two meanings agree. It is checked by eye,
one operation at a time; `IO` itself has no semantics to prove it against.

The world is not passive. Rely-guarantee says what the rest of it may do while the program runs:
here, more input may arrive, and nobody else writes to the program's output. That is the rely,
and the specification holds whatever the world does within it. -/

/-! ### The free monad: plumbing, written once for any operations -/

/-- Done, or an operation and what follows from its result. -/
inductive Freer (F : Type → Type) (α : Type) : Type 1 where
  | pure : α → Freer F α
  | op {β : Type} : F β → (β → Freer F α) → Freer F α

variable {F : Type → Type}

def Freer.bind {α β : Type} : Freer F α → (α → Freer F β) → Freer F β
  | .pure a, k => k a
  | .op o c, k => .op o fun b => (c b).bind k

instance : Monad (Freer F) where
  pure := .pure
  bind := Freer.bind

/-- Perform one operation. -/
def Freer.lift {α : Type} (o : F α) : Freer F α := .op o .pure

/-- Interpret a program in any monad, given each operation's meaning there. -/
def Freer.foldM {m : Type → Type u} [Monad m] (h : {β : Type} → F β → m β) {α : Type} :
    Freer F α → m α
  | .pure a => Pure.pure a
  | .op o c => h o >>= fun b => (c b).foldM h

/-! ### The interactions, and a program -/

/-- Line-based console interaction. -/
inductive Console : Type → Type where
  | readLine : Console String
  | writeLine : String → Console Unit

def readLine : Freer Console String := Freer.lift .readLine
def writeLine (s : String) : Freer Console Unit := Freer.lift (.writeLine s)

/-- The program: ask for a name, read it, and answer. -/
def greet : Freer Console String := do
  writeLine "What is your name?"
  let name ← readLine
  if name.isEmpty then
    writeLine "Goodbye, stranger."
  else
    writeLine s!"Hello, {name}!"
  pure name

/-! ### Its meaning in `IO`: it runs -/

/-- Each interaction in `IO`: standard input and output. -/
def Console.inIO {β : Type} : Console β → IO β
  | .readLine => do
    let line ← (← IO.getStdin).getLine
    pure (line.dropSuffix "\n").copy
  | .writeLine s => IO.println s

/-- Run a program with the given text as its standard input. -/
def runWithInput {α : Type} (input : String) (x : Freer Console α) : IO α := do
  let buf ← IO.mkRef { data := input.toUTF8 }
  IO.withStdin (IO.FS.Stream.ofBuffer buf) (x.foldM Console.inIO)

/-- info: What is your name?
Hello, Ada! -/
#guard_msgs in
#eval discard <| runWithInput "Ada\n" greet

/-- info: What is your name?
Goodbye, stranger. -/
#guard_msgs in
#eval discard <| runWithInput "" greet

/-! ### Its meaning in `Comp`: it is proved

The world, as the program sees it: the lines still to be read, and the lines written. -/

structure World where
  input : List String
  output : List String

/-- The first line of the input, and the rest; `""` once it is exhausted. -/
def World.take : List String → String × List String
  | [] => ("", [])
  | l :: ls => (l, ls)

section Semantics

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set World)] [SyncSteps C World]

/-- Each interaction in `Comp`: one atomic step on the world. -/
noncomputable def Console.inComp {β : Type} : Console β → Comp C β
  | .readLine => Comp.atomic fun w => ((World.take w.input).1, { w with input := (World.take w.input).2 })
  | .writeLine s => Comp.atomic fun w => ((), { w with output := w.output ++ [s] })

/-- The program in `Comp`. -/
noncomputable def inComp {α : Type} (x : Freer Console α) : Comp C α :=
  x.foldM (m := Comp C) fun o => Console.inComp o

theorem inComp_bind {α β : Type} (x : Freer Console α) (f : α → Freer Console β) :
    inComp (C := C) (x >>= f) = inComp x >>= fun a => inComp (f a) := by
  induction x with
  | pure a => exact (pure_bind (f := fun a => inComp (C := C) (f a)) a).symm
  | op o c ih =>
    change (Console.inComp o >>= fun b => inComp (C := C) ((c b).bind f)) =
      (Console.inComp o >>= fun b => inComp (c b)) >>= _
    rw [bind_assoc]
    exact congrArg _ (funext ih)

/-- The interpretation into `Comp` is a monad morphism, so `rg_vcgen` takes it through the
program's binds. -/
noncomputable instance : RGInterp (Freer Console) C where
  interp := inComp
  interp_pure _ := rfl
  interp_bind := inComp_bind

@[rg_unfold] theorem interp_readLine :
    RGInterp.interp (C := C) readLine = Console.inComp .readLine :=
  bind_pure (Console.inComp (C := C) .readLine)

@[rg_unfold] theorem interp_writeLine (s : String) :
    RGInterp.interp (C := C) (writeLine s) = Console.inComp (.writeLine s) :=
  bind_pure (Console.inComp (C := C) (.writeLine s))

@[rg_unfold] theorem inComp_readLine : Console.inComp (C := C) .readLine =
    Comp.atomic fun w => ((World.take w.input).1, { w with input := (World.take w.input).2 }) :=
  rfl

@[rg_unfold] theorem inComp_writeLine (s : String) : Console.inComp (C := C) (.writeLine s) =
    Comp.atomic fun w => ((), { w with output := w.output ++ [s] }) := rfl

/-- What the rest of the world may do meanwhile: more input may arrive, after what is already
there, and nobody else writes to the program's output. -/
def world : Set (World × World) :=
  {p | (∃ more, p.2.input = p.1.input ++ more) ∧ p.2.output = p.1.output}

instance : SetRel.IsRefl world := ⟨fun _ => ⟨⟨[], (List.append_nil _).symm⟩, rfl⟩⟩

instance : SetRel.IsTrans world :=
  ⟨fun _ _ _ ⟨⟨m₁, i₁⟩, o₁⟩ ⟨⟨m₂, i₂⟩, o₂⟩ =>
    ⟨⟨m₁ ++ m₂, by rw [i₂, i₁, List.append_assoc]⟩, o₂.trans o₁⟩⟩

/-- The answer to a name. -/
def answer (name : String) : String :=
  if name.isEmpty then "Goodbye, stranger." else s!"Hello, {name}!"

/-- And what is proved of it, whatever the world does within its rely: the program writes
exactly the question and then the answer to the name it returns, and that name is the first line
of input, if there was one when it started. -/
example : RGInterp.interp (C := C) greet ≤
    Comp.spec fun name => rgt world Set.univ
      {x | x.2.output = x.1.output ++ ["What is your name?", answer name] ∧
        ∀ l ls, x.1.input = l :: ls → name = l} := by
  rg_vcgen with grind [world, answer, World.take]

end Semantics

end Showcase.Programs
