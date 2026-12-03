import RGAlgebra

/-!
# 4. Monadic programs as commands, and other monads embedded in them

A program returning `β` is a pair of commands, sorted by outcome: the runs that return each `b`,
and the runs that never return (`RGAlgebra.Comp C β`). It is a lawful monad, so Lean's `do`
notation, `StateT` and `ExceptT` work over it unchanged. Its specifications are programs too,
`Comp.spec q`, so `m ≤ Comp.spec q` says the program meets the specification.

Other monads are verified through it:

* a monad whose meaning is definable in Lean gets a monad morphism into programs
  (`RGAlgebra.RGInterp`), as `Std.Do` interprets monads into predicate transformers;
* a program meant to *run*, for instance in `IO`, is written once against an interface of
  effects (`RGAlgebra.MonadWorld`), proved at `Comp`, and run at `IO` (`WorldIO`).
-/

universe u

namespace Showcase.Programs

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set ℕ)] [SyncSteps C ℕ]

/-! ### Programs are a lawful monad -/

example : LawfulMonad (Comp C) := inferInstance

/-- An increment of the shared counter, as one program step. -/
def inc : Set (ℕ × ℕ) := {x | x.2 = x.1 + 1}

/-- A program with a local accumulator in `StateT`, around shared steps. -/
def bumpTwice : StateT ℕ (Comp C) Unit := do
  modify (· + 1)
  (Comp.pstep inc : Comp C Unit)
  modify (· + 1)
  (Comp.pstep inc : Comp C Unit)

/-! ### A monad interpreted into programs: computations as data -/

/-- A freer monad: done, or an operation and what follows from its result. -/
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

def Freer.lift {α : Type} (o : F α) : Freer F α := .op o .pure

/-- Counter operations. -/
inductive Op : Type → Type where
  | incr : Op Unit
  | get : Op ℕ

/-- Each operation is handled as an atomic step on the counter. -/
noncomputable def handle {β : Type} : Op β → Comp C β
  | .incr => Comp.atomic fun n => ((), n + 1)
  | .get => Comp.atomic fun n => (n, n)

noncomputable def Freer.interp {α : Type} : Freer Op α → Comp C α
  | .pure a => (Pure.pure a : Comp C α)
  | .op o c => handle o >>= fun b => (c b).interp

theorem Freer.interp_bind {α β : Type} (x : Freer Op α) (f : α → Freer Op β) :
    (x >>= f).interp (C := C) = x.interp >>= fun a => (f a).interp := by
  induction x with
  | pure a => exact (pure_bind (f := fun a => (f a).interp (C := C)) a).symm
  | op o c ih =>
    change (handle o >>= fun b => ((c b).bind f).interp (C := C)) =
      (handle o >>= fun b => (c b).interp) >>= _
    rw [bind_assoc]
    exact congrArg _ (funext ih)

/-- The monad morphism. -/
noncomputable instance : RGInterp (Freer Op) C where
  interp := Freer.interp
  interp_pure _ := rfl
  interp_bind := Freer.interp_bind

@[rg_unfold] theorem interp_incr :
    RGInterp.interp (C := C) (Freer.lift Op.incr) = Comp.atomic fun n => ((), n + 1) :=
  bind_pure (handle (C := C) Op.incr)

@[rg_unfold] theorem interp_get :
    RGInterp.interp (C := C) (Freer.lift Op.get) = Comp.atomic fun n => (n, n) :=
  bind_pure (handle (C := C) Op.get)

def twiceThenRead : Freer Op ℕ := do
  Freer.lift .incr
  Freer.lift .incr
  Freer.lift .get

/-- Alone (the environment only stutters), it reads two more than it started with. -/
example : RGInterp.interp (C := C) twiceThenRead ≤
    Comp.spec fun r => rgt (Set.diagonal ℕ) Set.univ {x | r = x.1 + 2 ∧ x.2 = r} := by
  rg_vcgen with grind

/-! ### Written once, proved at programs, run in `IO` -/

/-- Two increments, against the effect interface. -/
def twice {m : Type → Type u} [Monad m] [MonadWorld ℕ m] : m Unit := do
  MonadWorld.atomic fun n => ((), n + 1)
  MonadWorld.atomic fun n => ((), n + 1)

/-- Proved at programs. -/
example : (twice : Comp C Unit) ≤
    Comp.spec fun _ => rgt (Set.diagonal ℕ) Set.univ {x | x.2 = x.1 + 2} := by
  rg_vcgen with grind

/-- info: 2 -/
#guard_msgs in
#eval show IO Unit from do
  let ((), n) ← (twice : WorldIO ℕ Unit).run 0
  IO.println n

end Showcase.Programs
