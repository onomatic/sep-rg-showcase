import RGAlgebra

/-!
# 6. Data refinement

A data structure is a block: its representation is hidden, and clients see only an observable
part through a lens (`RGAlgebra.block`). `Implements vc ic mc va ia ma` says every behaviour a
client can observe of the concrete block is one of the abstract block: `vc`, `ic` and `mc` are
the concrete observable lens, initial states and program, `va`, `ia` and `ma` the abstract ones.
`ImplementsC` is the same for programs returning values, and `hiddenLens σ` the lens through
which clients see nothing. The statement is about the two programs only; the coupling is how it
is proved, not part of what is proved.

1. **A functional coupling** (a retrieve function from concrete to abstract states): `dr_vcgen`
   reduces the refinement to sequential conditions on the program, with threads inside the
   block handled by the rely-guarantee rule. For refining a parallel program *thread by thread*,
   coupled refinement (`CoupledRef`) is a congruence for `⨾`, `∥` and iteration.
2. **A truly relational coupling**, a function in neither direction: the block-level rule
   `Implements.of_rgt` reduces the refinement to conditions on the coupling, the proof giving
   an abstract state coupled to each concrete one.
-/

namespace Showcase.DataRefinement

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Optics

set_option linter.unusedSectionVars false

/-! `K σ` below is a command algebra for each state type `σ`, with the maps between them that
relate concrete and abstract states (`StateMaps`, S3). -/

variable {K : Type → Type} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [StateMaps K] [∀ σ, InfiniteSync (K σ) σ]

/-! ## 1. A functional coupling -/

/-! ### A counter hidden in two cells -/

/-- The retrieve function: the count the two cells hold. -/
def sum (p : ℕ × ℕ) : ℕ := p.1 + p.2

/-- Fetch-and-increment: read the count, bump the first cell, return what was read. -/
noncomputable def fetchInc : Comp (K (ℕ × ℕ)) ℕ := do
  let n ← Comp.read sum
  Comp.pstep {x : (ℕ × ℕ) × (ℕ × ℕ) | x.2 = (x.1.1 + 1, x.1.2)}
  pure n

/-- Abstract: add one to the count, returning the count before. -/
def fetchIncA (b : ℕ) : Set (ℕ × ℕ) := {x | x.2 = x.1 + 1 ∧ b = x.1}

/-- With nothing observable and no interference, the conditions are those of sequential
data refinement. -/
example : ImplementsC (hiddenLens (ℕ × ℕ)) {p | p = (0, 0)} (fetchInc (K := K))
    (hiddenLens ℕ) {n | n = 0} (Comp.spec fun b => tspec (fetchIncA b)) := by
  -- `dr_vcgen` takes the retrieve function.
  dr_vcgen sum with grind [sum, fetchIncA]

/-! ### Two threads inside the block -/

noncomputable def incL : Comp (K (ℕ × ℕ)) Unit := Comp.pstep {x | x.2 = (x.1.1 + 1, x.1.2)}
noncomputable def incR : Comp (K (ℕ × ℕ)) Unit := Comp.pstep {x | x.2 = (x.1.1, x.1.2 + 1)}

/-- The first cell stays put. -/
def fstFix : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {x | x.2.1 = x.1.1}

/-- The second cell stays put. -/
def sndFix : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {x | x.2.2 = x.1.2}

instance : SetRel.IsRefl fstFix := ⟨fun _ => rfl⟩
instance : SetRel.IsTrans fstFix := ⟨fun _ _ _ (h₁ : _ = _) (h₂ : _ = _) => h₂.trans h₁⟩
instance : SetRel.IsRefl sndFix := ⟨fun _ => rfl⟩
instance : SetRel.IsTrans sndFix := ⟨fun _ _ _ (h₁ : _ = _) (h₂ : _ = _) => h₂.trans h₁⟩

omit [StateMaps K] [∀ σ, InfiniteSync (K σ) σ] in
@[rg_spec] theorem incL_le : (incL : Comp (K (ℕ × ℕ)) Unit) ≤
    Comp.spec fun _ => rgt fstFix sndFix {x | x.2.1 = x.1.1 + 1} := by
  rg_vcgen with rg_auto [fstFix, sndFix]

omit [StateMaps K] [∀ σ, InfiniteSync (K σ) σ] in
@[rg_spec] theorem incR_le : (incR : Comp (K (ℕ × ℕ)) Unit) ≤
    Comp.spec fun _ => rgt sndFix fstFix {x | x.2.2 = x.1.2 + 1} := by
  rg_vcgen with rg_auto [fstFix, sndFix]

/-- Bumping both cells in parallel implements adding two to the count. -/
example : ImplementsC (hiddenLens (ℕ × ℕ)) {p | p = (0, 0)} (Comp.par incL incR : Comp (K _) _)
    (hiddenLens ℕ) {n | n = 0} (Comp.spec fun _ => tspec {x | x.2 = x.1 + 2}) := by
  dr_vcgen sum with grind [sum, fstFix, sndFix]

/-! ### Thread by thread: a parallel program refining a parallel program

Two abstract counters, kept concretely doubled. A loop adding two to a cell refines a loop
adding one to its counter, step by step, with no specification in between; coupled refinement is
a congruence, so the two loops in parallel refine the two abstract loops in parallel.

`CoupledRef Dbl c a`: the concrete command `c` refines the abstract `a` step by step, under the
coupling `Dbl`, a relation between a concrete state (`p.1`) and an abstract one (`p.2`), not a
relation between a start and an end. `atom g r` is one step, the program's in `g` or the
environment's in `r` (S2). For each loop, the condition is that from coupled states a concrete
step has an abstract step that keeps them coupled. -/

section ThreadByThread

variable [SubsetMaps K]

def Dbl : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {p | p.1.1 = 2 * p.2.1 ∧ p.1.2 = 2 * p.2.2}

def addFst (k : ℕ) : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {x | x.2.1 = x.1.1 + k ∧ x.2.2 = x.1.2}
def addSnd (k : ℕ) : Set ((ℕ × ℕ) × (ℕ × ℕ)) := {x | x.2.2 = x.1.2 + k ∧ x.2.1 = x.1.1}

theorem fst_loop :
    CoupledRef Dbl (iter (atom (addFst 2) Set.univ) : K (ℕ × ℕ)) (iter (atom (addFst 1) Set.univ)) :=
  (CoupledRef.atom (rc := Set.univ) (ra := Set.univ)
    (fun x hx => by simp only [Set.mem_inter_iff, mem_relPre, relOn, Dbl, addFst,
      Set.mem_ofPred_eq] at hx ⊢; omega)
    (fun _ _ => trivial)).iter

theorem snd_loop :
    CoupledRef Dbl (iter (atom (addSnd 2) Set.univ) : K (ℕ × ℕ)) (iter (atom (addSnd 1) Set.univ)) :=
  (CoupledRef.atom (rc := Set.univ) (ra := Set.univ)
    (fun x hx => by simp only [Set.mem_inter_iff, mem_relPre, relOn, Dbl, addSnd,
      Set.mem_ofPred_eq] at hx ⊢; omega)
    (fun _ _ => trivial)).iter

example :
    CoupledRef Dbl
      (iter (atom (addFst 2) Set.univ) ∥ iter (atom (addSnd 2) Set.univ) : K (ℕ × ℕ))
      (iter (atom (addFst 1) Set.univ) ∥ iter (atom (addSnd 1) Set.univ)) :=
  fst_loop.par snd_loop

end ThreadByThread

/-! ## 2. A truly relational coupling

A hidden counter publishes its parity to a cell clients can see. Concretely it counts up by one;
abstractly, the specification only says the count moved by an odd amount. The coupling relates
counts of the same parity: neither determines the other, so there is no retrieve function either
way. The block-level rule reduces the refinement to conditions on the coupling only; the proof
gives an abstract state coupled to each concrete one (`hinit`, `hgD`). -/

structure CState where
  n : ℕ
  out : ℕ

structure AState where
  m : ℕ
  out : ℕ

instance : Nonempty CState := ⟨⟨0, 0⟩⟩
instance : Nonempty AState := ⟨⟨0, 0⟩⟩

def outC : LawfulLens CState ℕ where
  get s := s.out
  set s v := { s with out := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

def outA : LawfulLens AState ℕ where
  get s := s.out
  set s v := { s with out := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The coupling: the counts have the same parity. -/
def Par : Set (CState × AState) := {x | x.1.n % 2 = x.2.m % 2}

/-- Concrete rely: clients leave the count alone. -/
def rc : Set (CState × CState) := {x | x.2.n = x.1.n}

/-- Concrete guarantee: the count never goes down. -/
def gc : Set (CState × CState) := {x | x.1.n ≤ x.2.n}

/-- Concrete postcondition: one step up, publishing the parity. -/
def qc : Set (CState × CState) := {x | x.2.n = x.1.n + 1 ∧ x.2.out = x.2.n % 2}

/-- Abstract: the parity flips, and is published. -/
def qa : Set (AState × AState) := {x | x.2.m % 2 = (x.1.m + 1) % 2 ∧ x.2.out = x.2.m % 2}

theorem parity_implements :
    Implements outC {s | s.n = 0} (rgt rc gc qc : K CState)
      outA {s | s.m = 0} (rgt Set.univ Set.univ qa) := by
  refine Implements.of_rgt outC outA Par ?hR ?hinit le_rfl ?hr ?hgD ?hg ?hq
  -- Clients changing the published cell keep the coupling.
  case hR => intro c a u h _; exact h
  -- Initially coupled: an abstract state at zero.
  case hinit =>
    rintro ⟨n, out⟩ (rfl : n = 0)
    exact ⟨⟨0, out⟩, rfl, rfl, rfl⟩
  -- What the abstract rely allows clients, the concrete one does.
  case hr => intro c a u _ _ _; exact rfl
  -- The witness: an abstract state with the same count.
  case hgD => intro _ c' _ _; exact ⟨⟨c'.n, c'.out⟩, rfl, rfl⟩
  -- The abstract guarantee is anything.
  case hg => intros; trivial
  -- Between coupled states, the concrete postcondition gives the abstract one.
  case hq =>
    rintro c a c' a' (hca : c.n % 2 = a.m % 2) (hca' : c'.n % 2 = a'.m % 2) - (ho : c'.out = a'.out)
      ⟨(h₁ : c'.n = c.n + 1), (h₂ : c'.out = c'.n % 2)⟩
    change a'.m % 2 = (a.m + 1) % 2 ∧ a'.out = a'.m % 2
    omega

end Showcase.DataRefinement
