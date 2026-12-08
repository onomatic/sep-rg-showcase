import RGAlgebra

/-!
# 7. Talking to the outside world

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

This is a shallow embedding of the `IO` monad's semantics, not a model of executable code. What
is proved is about the program's meaning in `Comp`, on a model of the world; its meaning in `IO`
is how the same term runs. Nothing is claimed of the compiled code or of the files on disk: the
table is the abstraction, each operation's step in `Comp` standing for what it does in `IO`, as
running two programs in two `IO` tasks stands for their parallel composition.

The world is not passive. Rely-guarantee says what the rest of it may do while the program runs:
here, more input may arrive, and nobody else writes to the program's output. That is the rely,
and the specification holds whatever the world does within it.

Two examples: a console program, asking a name and answering, proved under that rely; and files
shared with other processes,
where writing a file and reading it back returns what was written, under the rely that nobody
else writes the file. Two threads, each with its own file, are proved one at a time and run on
real files in two `IO` tasks.
-/

universe u

namespace Showcase.OutsideWorld

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra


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

/-- Interpreting is a monad morphism, whatever the operations mean. -/
theorem Freer.foldM_bind {m : Type → Type u} [Monad m] [LawfulMonad m]
    (h : {β : Type} → F β → m β) {α β : Type} (x : Freer F α) (f : α → Freer F β) :
    (x >>= f).foldM h = x.foldM h >>= fun a => (f a).foldM h := by
  induction x with
  | pure a => exact (pure_bind (m := m) a fun a => (f a).foldM h).symm
  | op o c ih =>
    change (h o >>= fun b => ((c b).bind f).foldM h) = (h o >>= fun b => (c b).foldM h) >>= _
    rw [bind_assoc]
    exact congrArg _ (funext ih)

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

/-- The interpretation into `Comp` is a monad morphism, so `rg_vcgen` takes it through the
program's binds. -/
noncomputable instance : RGInterp (Freer Console) C where
  interp := inComp
  interp_pure _ := rfl
  interp_bind := Freer.foldM_bind _

/-! The lemmas marked `@[rg_unfold]` tell `rg_vcgen` what each interaction is in `Comp`: the
interpretation of the operation, and then its step. -/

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
of input, if there was one when it started. The guarantee `Set.univ` promises nothing to
others. -/
example : RGInterp.interp (C := C) greet ≤
    Comp.spec fun name => rgt world Set.univ
      {x | x.2.output = x.1.output ++ ["What is your name?", answer name] ∧
        ∀ l ls, x.1.input = l :: ls → name = l} := by
  rg_vcgen with grind [world, answer, World.take]

end Semantics

/-! ### Files shared with other processes

Write a file and read it back, and you get what you wrote, unless someone else wrote the file in
between. The program alone cannot know that nobody did: it is a fact about the rest of the
system, and rely-guarantee is where it is stated. The program *relies* on nobody else writing its
file, and *guarantees* to write no other. Under that rely, the round trip returns what was
written.

Two programs side by side, each with its own file, then meet each other's rely by their
guarantees, so both round trips hold at once, proved one thread at a time. Were both to write the
same file, neither rely would hold, and the round trip could not be proved: rightly, since it can
fail.

| interaction | in `IO` | in `Comp` |
| --- | --- | --- |
| `readFile p` | `IO.FS.readFile p` | one atomic step: the contents of `p` |
| `writeFile p s` | `IO.FS.writeFile p s` | one atomic step: `p` now contains `s` |
| two programs side by side | each in its own task (`IO.asTask`) | parallel composition, `Comp.par` |
-/

/-- Whole files, by path. -/
inductive Files : Type → Type where
  | read : String → Files String
  | write : String → String → Files Unit

def readFile (path : String) : Freer Files String := Freer.lift (.read path)
def writeFile (path contents : String) : Freer Files Unit := Freer.lift (.write path contents)

/-- Write a file, then read it back. -/
def roundTrip (path contents : String) : Freer Files String := do
  writeFile path contents
  readFile path

/-! #### In `IO`: it runs, on real files, in two tasks at once -/

def Files.inIO {β : Type} : Files β → IO β
  | .read p => IO.FS.readFile p
  | .write p s => IO.FS.writeFile p s

/-- Two programs side by side, the first in its own task. -/
def sideBySide {α β : Type} (x : IO α) (y : IO β) : IO (α × β) := do
  let t ← IO.asTask x
  let b ← y
  let a ← IO.ofExcept (← IO.wait t)
  pure (a, b)

-- It runs, writing under `.lake/demo/`. The proof below is about the model of the disk, with
-- paths `"a.txt"` and `"b.txt"`: nothing is claimed of these files.
/-- info: (apples, pears) -/
#guard_msgs in
#eval show IO Unit from do
  IO.FS.createDirAll ".lake/demo"
  let r ← sideBySide ((roundTrip ".lake/demo/a.txt" "apples").foldM Files.inIO)
    ((roundTrip ".lake/demo/b.txt" "pears").foldM Files.inIO)
  IO.println r

/-! #### In `Comp`: it is proved, one thread at a time -/

/-- The file system: what each path contains. -/
abbrev Disk := String → String

section FileSemantics

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set Disk)] [SyncSteps C Disk]

noncomputable def Files.inComp {β : Type} : Files β → Comp C β
  | .read p => Comp.atomic fun d => (d p, d)
  | .write p s => Comp.atomic fun d => ((), Function.update d p s)

noncomputable instance : RGInterp (Freer Files) C where
  interp x := x.foldM (m := Comp C) fun o => Files.inComp o
  interp_pure _ := rfl
  interp_bind := Freer.foldM_bind _

@[rg_unfold] theorem interp_readFile (p : String) :
    RGInterp.interp (C := C) (readFile p) = Comp.atomic fun d => (d p, d) :=
  bind_pure (Files.inComp (C := C) (.read p))

@[rg_unfold] theorem interp_writeFile (p s : String) :
    RGInterp.interp (C := C) (writeFile p s) =
      Comp.atomic fun d => ((), Function.update d p s) :=
  bind_pure (Files.inComp (C := C) (.write p s))

/-- The rely: nobody else writes `path`. -/
def untouched (path : String) : Set (Disk × Disk) := {x | x.2 path = x.1 path}

/-- The guarantee: only `path` is written. -/
def onlyWrites (path : String) : Set (Disk × Disk) := {x | ∀ q, q ≠ path → x.2 q = x.1 q}

instance (path : String) : SetRel.IsRefl (untouched path) := ⟨fun _ => rfl⟩
instance (path : String) : SetRel.IsTrans (untouched path) :=
  ⟨fun _ _ _ (h₁ : _ = _) (h₂ : _ = _) => h₂.trans h₁⟩

/-- One thread: relying on nobody else writing its file, and writing no other, it reads back
what it wrote, and leaves it there. -/
theorem roundTrip_le (path contents : String) :
    RGInterp.interp (C := C) (roundTrip path contents) ≤
      Comp.spec fun r => rgt (untouched path) (onlyWrites path)
        {x | r = contents ∧ x.2 path = contents} := by
  rg_vcgen with rg_auto [untouched, onlyWrites]

variable [InfiniteSync C Disk]

/-- Two threads side by side, on different files: each one's guarantee gives the other its rely,
so both round trips hold, relying only on nobody else writing either file. Proved by the
rely-guarantee rule directly (`Comp.par_le_spec_rgt`), from the two threads' specifications:
the first two goals are each thread's guarantee within the other's rely, the last that the
postconditions together give the one asked for. -/
theorem roundTrips_le :
    Comp.par (RGInterp.interp (C := C) (roundTrip "a.txt" "apples"))
        (RGInterp.interp (C := C) (roundTrip "b.txt" "pears")) ≤
      Comp.spec fun r => rgt (untouched "a.txt" ∩ untouched "b.txt")
        (onlyWrites "a.txt" ∪ onlyWrites "b.txt")
        {x | r = ("apples", "pears") ∧ x.2 "a.txt" = "apples" ∧ x.2 "b.txt" = "pears"} := by
  refine (Comp.par_le_spec_rgt (roundTrip_le _ _) (roundTrip_le _ _) ?_ ?_).trans
    (Comp.spec_mono fun r => rgt_mono ?_)
  · rintro x (h | h)
    · exact h.1
    · exact h "a.txt" (by decide)
  · rintro x (h | h)
    · exact h.2
    · exact h "b.txt" (by decide)
  · rintro x ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨Prod.ext h₁ h₃, h₂, h₄⟩

end FileSemantics

end Showcase.OutsideWorld
