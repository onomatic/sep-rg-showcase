import RGAlgebra
import SepRG.Cells

/-!
# 4. Ordinary monadic Lean code, with a rely-guarantee semantics

Programs are ordinary monadic Lean code, and get their meaning in the algebra automatically,
because their monad reduces to commands. They need not be written with the algebra in mind.

1. **The `Comp` monad.** A program returning `β` is a pair of commands sorted by outcome: the runs
   returning each `b`, and the runs that never return (`RGAlgebra.Comp C β`). It is a lawful
   monad: programs read and write variables (reference cells), branch, loop and fork threads as
   usual, and reduce mechanically to terms of the algebra: reads to tests, writes to steps,
   `bind` to `⨾`, loops to `iter`.
2. **Code in other monads.** Code written in `Option` is carried into `Comp` by a monad morphism
   (`RGAlgebra.RGInterp`): failure becomes abort. Code written for the state monad, using Lean's
   own `get` and `modify`, runs in `StateM` and is verified in `Comp`, where each state operation
   is one atomic step.
3. **`IO`.** Code meant to run is written against a free monad of its operations. One
   interpretation runs it in `IO`; a monad morphism into `Comp` gives it its semantics. The same
   program term is run, and proved.
-/

universe u

namespace Showcase.Programs

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Steps SepRG Classical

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

Variables are reference cells, read and written as usual; the state is their contents. A program
reduces to commands mechanically: the runs returning `n` are a term of the algebra in which

* a read of `x` becomes a test that `x` holds the value read, chosen among all values (`⨆`);
* a write becomes a step of the program, padded by steps of the environment (`pstep`, that is
  `idle ⨾ π r ⨾ idle`), since other threads may act around it;
* `bind` becomes `⨾`, and `if` on a value read becomes a case split under its test. -/

/-- The contents of the cells holding naturals. -/
abbrev H := IO.Ref ℕ → ℕ

section Cells

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set H)] [SyncSteps C H]

omit [Tests C (Set H)] [SyncSteps C H] in
/-- Reading, then continuing: the runs are those starting with each value, then continuing. -/
theorem read_bind_ret {α β γ : Type} [SeqTests C (Set α)] (f : α → β) (k : β → Comp C γ)
    (g : γ) : (Comp.read f >>= k).ret g = ⨆ b, τ {s | f s = b} ⨾ (k b).ret g :=
  bot_sup_eq _

/-- Move what is in `x` into `y`, and return the total. -/
noncomputable def moveInto (x y : IO.Ref ℕ) : Comp C ℕ := do
  let a ← MonadHeap.get x
  let b ← MonadHeap.get y
  MonadHeap.set y (b + a)
  MonadHeap.set x 0
  MonadHeap.get y

/-- The runs of `moveInto` returning `n`, as a term of the algebra. -/
example (x y : IO.Ref ℕ) (n : ℕ) : (moveInto x y : Comp C ℕ).ret n =
    ⨆ a, τ {h : H | h x = a} ⨾ ⨆ b, τ {h : H | h y = b} ⨾
      (pstep (lensWrite (cellLens y) fun _ => b + a) ⨾
        (pstep (lensWrite (cellLens x) fun _ => 0) ⨾ τ {h : H | h y = n})) := by
  simp only [moveInto, MonadHeap.get, MonadHeap.set, Comp.pstep, read_bind_ret,
    Comp.cmd_bind_ret]
  rfl

/-- Its specification, with no interference. -/
example (x y : IO.Ref ℕ) (hxy : x ≠ y) : (moveInto x y : Comp C ℕ) ≤
    Comp.spec fun n => rgt (Set.diagonal H) Set.univ
      {s | n = s.1 x + s.1 y ∧ s.2 x = 0 ∧ s.2 y = n} := by
  unfold moveInto
  rg_vcgen
  intro h₀
  simp [HasHeap.heap, Function.update_of_ne hxy.symm, Nat.add_comm]

/-! ### Control flow -/

/-- Decrement `x` if it is positive. -/
noncomputable def decIfPos (x : IO.Ref ℕ) : Comp C Unit := do
  let a ← MonadHeap.get x
  if 0 < a then MonadHeap.set x (a - 1)

/-- The conditional is a case split on the value read. -/
example (x : IO.Ref ℕ) : (decIfPos x : Comp C Unit).ret () =
    ⨆ a, τ {h : H | h x = a} ⨾
      (if 0 < a then pstep (lensWrite (cellLens x) fun _ => a - 1) else nil) := by
  simp only [decIfPos, MonadHeap.get, MonadHeap.set, Comp.pstep, read_bind_ret]
  refine iSup_congr fun a => ?_
  split_ifs
  · rfl
  · simp [Comp.pure_ret, Comp.unit]

/-! ### Iteration

A loop is the ω-iteration `iter` of the algebra, over a matrix of programs indexed by what the
loop carries (`Comp.loop`); a `for` loop over a list unrolls into sequential composition. -/

/-- One iteration: stop at zero, otherwise count down and go on. -/
noncomputable def drainStep (x : IO.Ref ℕ) (_ : Unit) : Comp C (Unit ⊕ Unit) := do
  let a ← MonadHeap.get x
  if a = 0 then pure (.inr ())
  else do
    MonadHeap.set x (a - 1)
    pure (.inl ())

/-- Count `x` down to zero. -/
noncomputable def drain (x : IO.Ref ℕ) : Comp C Unit := Comp.loop (drainStep x) ()

/-- The loop is, by definition, the iteration of its body. -/
example (x : IO.Ref ℕ) :
    (drain x : Comp C Unit) = iter (Comp.body (drainStep x)) (.inl ()) >>= Comp.exits := rfl

/-- Move units from `x` to `y`, `k` times. -/
noncomputable def transfer (x y : IO.Ref ℕ) (k : ℕ) : Comp C Unit := do
  for _ in [0:k] do
    let a ← MonadHeap.get x
    if 0 < a then
      MonadHeap.set x (a - 1)
      let b ← MonadHeap.get y
      MonadHeap.set y (b + 1)

/-- With no interference, the total is kept, by an invariant of the loop. -/
example (x y : IO.Ref ℕ) (hxy : x ≠ y) (k : ℕ) : (transfer x y k : Comp C Unit) ≤
    Comp.spec fun _ => rgt (Set.diagonal H) Set.univ {s | s.2 x + s.2 y = s.1 x + s.1 y} := by
  unfold transfer
  rg_vcgen [fun _ _ _ => rgt (Set.diagonal H) Set.univ {s : H × H | s.2 x + s.2 y = s.1 x + s.1 y}]
  case step =>
    intro s hs s' h
    rw [h]
    simp only [cellLens_get, cellLens_set, heap_get_fun, heap_set_fun] at hs ⊢
    simp only [Function.update_apply, hxy, hxy.symm, ite_true, ite_false]
    omega

/-! ### Threads -/

/-- A thread bumping a cell it owns. -/
@[rg_spec]
theorem bump_le (x : IO.Ref ℕ) : (MonadHeap.modify x (· + 1) : Comp C Unit) ≤
    Comp.spec fun _ => rgt (lensFixed (cellLens x)) (lensMoves (cellLens x) (· ≤ ·))
      {s : H × H | s.2 x = s.1 x + 1} := by
  rg_vcgen
  intro h₀ _ h₁ _ h₃
  simp only [lensFixed, Set.mem_ofPred_eq, cellLens_get, cellLens_set, heap_get_fun,
    heap_set_fun] at h₁ h₃
  rw [h₃, Function.update_self, h₁]

/-- Two threads, each bumping its own cell: both go up by one. -/
example [InfiniteSync C H] (x y : IO.Ref ℕ) (hxy : x ≠ y) :
    (do let _ ← Comp.par (MonadHeap.modify x (· + 1)) (MonadHeap.modify y (· + 1))
        pure () : Comp C Unit) ≤
    Comp.spec fun _ => rgt (Set.diagonal H) Set.univ
      {s | s.2 x = s.1 x + 1 ∧ s.2 y = s.1 y + 1} := by
  rg_vcgen
  exact fun _ _ h => h

end Cells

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

@[rg_unfold] theorem comp_modify (f : ℕ → ℕ) :
    (modify f : Comp C PUnit) = Comp.atomic fun n => (PUnit.unit, f n) := rfl

/-- And it is proved: with no interference, it returns two more than it started with. -/
example : (tickTwice : Comp C ℕ) ≤
    Comp.spec fun r => rgt (Set.diagonal ℕ) Set.univ {x | r = x.1 + 2 ∧ x.2 = r} := by
  unfold tickTwice
  rg_vcgen with grind

end StateOps

/-! ## 3. `IO`, through a free monad

The program is written once, as data: a free monad over its operations. Interpreted into `IO`,
it runs. Interpreted into `Comp`, by a monad morphism, it has a semantics, and `rg_vcgen` proves
it. -/

/-- A free monad: done, or an operation and what follows from its result. -/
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

/-- The operations: a shared counter, and logging. -/
inductive Op : Type → Type where
  | incr : Op Unit
  | get : Op ℕ
  | log : String → Op Unit

/-- The program, written once. -/
def prog : Freer Op ℕ := do
  Freer.lift (.log "incrementing twice")
  Freer.lift .incr
  Freer.lift .incr
  Freer.lift .get

/-! ### Run in `IO`: the counter in a reference cell, logging to standard output -/

def Op.runIO (ref : IO.Ref ℕ) {β : Type} : Op β → IO β
  | .incr => ref.modify (· + 1)
  | .get => ref.get
  | .log s => IO.println s

def Freer.runIO (ref : IO.Ref ℕ) {α : Type} : Freer Op α → IO α
  | .pure a => Pure.pure a
  | .op o c => o.runIO ref >>= fun b => (c b).runIO ref

/-- info: incrementing twice
2 -/
#guard_msgs in
#eval show IO Unit from do
  let ref ← IO.mkRef 0
  let n ← prog.runIO ref
  IO.println n

/-! ### Interpreted into programs: each operation an atomic step; logging changes nothing -/

section Semantics

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set ℕ)] [SyncSteps C ℕ]

noncomputable def Op.interp {β : Type} : Op β → Comp C β
  | .incr => Comp.atomic fun n => ((), n + 1)
  | .get => Comp.atomic fun n => (n, n)
  | .log _ => Pure.pure ()

noncomputable def Freer.interp {α : Type} : Freer Op α → Comp C α
  | .pure a => (Pure.pure a : Comp C α)
  | .op o c => o.interp >>= fun b => (c b).interp

theorem Freer.interp_bind {α β : Type} (x : Freer Op α) (f : α → Freer Op β) :
    (x >>= f).interp (C := C) = x.interp >>= fun a => (f a).interp := by
  induction x with
  | pure a => exact (pure_bind (f := fun a => (f a).interp (C := C)) a).symm
  | op o c ih =>
    change (o.interp >>= fun b => ((c b).bind f).interp (C := C)) =
      (o.interp >>= fun b => (c b).interp) >>= _
    rw [bind_assoc]
    exact congrArg _ (funext ih)

/-- The interpretation is a monad morphism. -/
noncomputable instance : RGInterp (Freer Op) C where
  interp := Freer.interp
  interp_pure _ := rfl
  interp_bind := Freer.interp_bind

@[rg_unfold] theorem interp_incr :
    RGInterp.interp (C := C) (Freer.lift Op.incr) = Comp.atomic fun n => ((), n + 1) :=
  bind_pure (Op.interp (C := C) Op.incr)

@[rg_unfold] theorem interp_get :
    RGInterp.interp (C := C) (Freer.lift Op.get) = Comp.atomic fun n => (n, n) :=
  bind_pure (Op.interp (C := C) Op.get)

@[rg_unfold] theorem interp_log (s : String) :
    RGInterp.interp (C := C) (Freer.lift (Op.log s)) = Pure.pure () :=
  bind_pure (Op.interp (C := C) (Op.log s))

/-- The same program, proved: with no interference, it returns two more than it started with. -/
example : RGInterp.interp (C := C) prog ≤
    Comp.spec fun r => rgt (Set.diagonal ℕ) Set.univ {x | r = x.1 + 2 ∧ x.2 = r} := by
  rg_vcgen with grind

end Semantics

end Showcase.Programs
