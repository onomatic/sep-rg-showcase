import RGAlgebra

/-!
# 4. Ordinary monadic Lean code, with a rely-guarantee semantics

Programs are written as ordinary monadic Lean code, and get their meaning in the algebra
automatically, because the monad they are written in reduces to commands.

1. **The `Comp` monad.** A program returning `β` is a pair of commands sorted by outcome: the
   runs returning each `b`, and the runs that never return (`RGAlgebra.Comp C β`). It is a lawful
   monad, so `do` notation, `if`, `match` and `for` all work, and `bind` *is* sequential
   composition of commands. Every program has a command, its runs (`Comp.run`).
2. **Programs in other monads.** Code in the option or state monad, layered over `Comp`
   (`OptionT`, `StateT`), runs down to a `Comp` program; failure and local state become part of
   the result.
3. **`IO`.** Code meant to run is written against a free monad of its operations. One
   interpretation runs it in `IO`; a monad morphism into `Comp` (`RGAlgebra.RGInterp`) gives it
   its semantics. The same program term is run, and proved.
-/

namespace Showcase.Programs

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Steps

/-! ## 1. Programs in `Comp` -/

section CompPrograms

variable {α : Type} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

/-- `bind` is sequential composition: two steps in `do` notation are the command `π r ⨾ π s`. -/
example (r s : Set (α × α)) : (do Comp.step r; Comp.step s : Comp C Unit) = Comp.cmd (π r ⨾ π s) :=
  Comp.cmd_bind_cmd _ _

/-- Running two programs in parallel is the parallel composition of their runs. -/
example {β γ : Type} (m₁ : Comp C β) (m₂ : Comp C γ) : (Comp.par m₁ m₂).run = m₁.run ∥ m₂.run :=
  Comp.run_par m₁ m₂

end CompPrograms

section Counter

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set ℕ)] [SyncSteps C ℕ]

def inc : Set (ℕ × ℕ) := {x | x.2 = x.1 + 1}

/-- Ordinary control flow: read the shared counter, and branch on what was read. -/
def topUp : Comp C Unit := do
  let n ← Comp.read id
  if n < 10 then Comp.pstep inc

/-- A loop. -/
def incN (k : ℕ) : Comp C Unit := do
  for _ in [0:k] do
    Comp.pstep inc

/-- Their meaning is a specification they meet: here, with no interference, `incN k` adds `k`. -/
example (k : ℕ) : (incN k : Comp C Unit) ≤
    Comp.spec fun _ => rgt (Set.diagonal ℕ) Set.univ {x | x.2 = x.1 + k} := by
  rg_vcgen [fun suf _ _ => rgt (Set.diagonal ℕ) Set.univ {x | x.2 = x.1 + suf.length}]
    with grind [inc]

/-! ## 2. Programs in the option and state monads

`OptionT` and `StateT` over `Comp`: failure and local state are ordinary Lean, and `.run` takes
the program down to `Comp`, where failure is the result `none` and the local state is part of the
result. -/

/-- Read the counter and halve it, failing on an odd count; then increment. -/
def halveThenInc : OptionT (Comp C) ℕ := do
  let n ← (Comp.read id : Comp C ℕ)
  if n % 2 = 1 then failure
  (Comp.pstep inc : Comp C Unit)
  pure (n / 2)

/-- A local accumulator in `StateT`, around shared steps. -/
def countedIncs : StateT ℕ (Comp C) Unit := do
  (Comp.pstep inc : Comp C Unit)
  modify (· + 1)
  (Comp.pstep inc : Comp C Unit)
  modify (· + 1)

/-- Down in `Comp`: the local count is part of the result, and only the shared steps remain. -/
example : (countedIncs.run 0 : Comp C (Unit × ℕ)) ≤
    Comp.spec fun r => rgt (Set.diagonal ℕ) Set.univ {x | x.2 = x.1 + 2 ∧ r.2 = 2} := by
  rg_vcgen with grind [inc]

/-- Failure is a result: when it does not fail, the program returned half the count it read. -/
example : (halveThenInc.run : Comp C (Option ℕ)) ≤
    Comp.spec fun r => rgt (Set.diagonal ℕ) Set.univ
      {x | ∀ h, r = some h → x.1 = 2 * h ∧ x.2 = x.1 + 1} := by
  rg_vcgen with grind [inc]

end Counter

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
