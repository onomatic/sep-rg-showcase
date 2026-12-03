import RGAlgebra
import SepRG

/-!
# 5. `rg_vcgen`: verification conditions for concurrent programs

`rg_vcgen` reduces `m ≤ Comp.spec …` to conditions about relations on states: it walks the
program, uses specifications marked `@[rg_spec]` for subprograms, invariants for loops, and the
rely-guarantee rule for `∥`, and hands what is left to a closing tactic (`with grind`).
-/

universe u

namespace Showcase.VCGen

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra

section Counter

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set ℕ)] [SyncSteps C ℕ]

def inc : Set (ℕ × ℕ) := {x | x.2 = x.1 + 1}

/-- `n` increments. -/
def Incs (n : ℕ) : Set (ℕ × ℕ) := {x | x.2 = x.1 + n}

/-- Straight-line code. -/
example : (do Comp.pstep inc; Comp.pstep inc : Comp C Unit) ≤
    Comp.spec fun _ => rgt (Set.diagonal ℕ) Set.univ {x | x.2 = x.1 + 2} := by
  rg_vcgen with grind [inc]

/-- A `for` loop, with its invariant. -/
example (n : ℕ) : (do for _ in [0:n] do Comp.pstep inc : Comp C Unit) ≤
    Comp.spec fun _ => rgt (Set.diagonal ℕ) Set.univ (Incs n) := by
  rg_vcgen [fun suf _ _ => rgt (Set.diagonal ℕ) Set.univ (Incs suf.length)] with grind [inc, Incs]

end Counter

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
    (both : Comp C Unit) ≤ Comp.spec fun _ => rgt (Set.diagonal W) Set.univ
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
