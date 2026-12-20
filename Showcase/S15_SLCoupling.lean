import RGAlgebra
import SepRG

/-!
# 15. A coupling in separation logic: two hidden structures in one state

A data structure holds two hidden counters and publishes their sum. Concretely the second
counter is kept doubled; abstractly it is kept as it is. Each step of the concrete program,
bumping one counter or publishing, is a step of the abstract one, so whatever clients see of
the concrete block they see of the abstract one:

    ⟪even ▸ progC⟫ outC ≤ ⟪univ ▸ progA⟫ outA

The coupling is an assertion in separation logic on the two states together
(`SepRG.Coupling`), one coupled pair of cells for each part (`SepRG.cell`): the published
values agree (`SepRG.obsAgree`), the first counters agree, and the concrete second counter is
twice the abstract one:

    P = obsAgree outC outA ∗ cell xC xA id ∗ cell y2C yA (2 · _)

The simulation is local (`SepRG.LocalSim`): from a coupled state beside any frame, each concrete
step is matched by an abstract one keeping the coupling and the frame. Each counter's step is
simulated under its own pair alone (`SepRG.LocalSim.cell`), each a line; publishing reads both
counters, so it is simulated under the whole coupling. The three combine by ownership
(`SepRG.LocalSim.sep`): a step on one pair of cells leaves the others where they were, which is
what the separating conjunction says. Nothing relates the counters' representations to each
other, and nothing has to.

`dr_vcgen sim` does the rest, as in S6: the simulation it asks for is the local one
(`SepRG.LocalSim.simObs`), and what it leaves about states is the coupling read as equalities
(`coupled_iff`), from the cells' being independent.
-/

namespace Showcase.SLCoupling

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Optics SepRG SepAlg SepAlg.LensRes
  PointedResource closedResource

variable {K : Type → Type} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K] [∀ σ, InfiniteSync (K σ) σ] [∀ σ, Subsystems (K σ) σ]

/-- The concrete structure: two counters, the second doubled, and the published sum. -/
structure CtrC where
  x : ℕ
  y2 : ℕ
  out : ℕ

/-- The abstract structure: two counters and the published sum. -/
structure CtrA where
  x : ℕ
  y : ℕ
  out : ℕ

instance : Nonempty CtrC := ⟨⟨0, 0, 0⟩⟩
instance : Nonempty CtrA := ⟨⟨0, 0, 0⟩⟩

/-- The cells, as lenses of each structure. -/
def xC : LawfulLens CtrC ℕ where
  get s := s.x
  set s v := { s with x := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

def y2C : LawfulLens CtrC ℕ where
  get s := s.y2
  set s v := { s with y2 := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

def outC : LawfulLens CtrC ℕ where
  get s := s.out
  set s v := { s with out := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

def xA : LawfulLens CtrA ℕ where
  get s := s.x
  set s v := { s with x := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

def yA : LawfulLens CtrA ℕ where
  get s := s.y
  set s v := { s with y := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

def outA : LawfulLens CtrA ℕ where
  get s := s.out
  set s v := { s with out := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-! ### The programs -/

/-- Concrete steps: bump the first counter, add two to the doubled one, publish the sum. -/
def incXC : Set (CtrC × CtrC) := lensWrite xC (· + 1)
def addYC : Set (CtrC × CtrC) := lensWrite y2C (· + 2)
def pubC : Set (CtrC × CtrC) := {p | p.2 = outC.set p.1 (p.1.x + p.1.y2 / 2)}

/-- Abstract steps: bump either counter, publish the sum. -/
def incXA : Set (CtrA × CtrA) := lensWrite xA (· + 1)
def incYA : Set (CtrA × CtrA) := lensWrite yA (· + 1)
def pubA : Set (CtrA × CtrA) := {p | p.2 = outA.set p.1 (p.1.x + p.1.y)}

noncomputable def progC : K CtrC := atom incXC Set.univ ⨾ atom addYC Set.univ ⨾ atom pubC Set.univ
noncomputable def progA : K CtrA := atom incXA Set.univ ⨾ atom incYA Set.univ ⨾ atom pubA Set.univ

/-! ### The coupling -/

/-- The counters' pairs of cells: the first counters agree, the second is doubled concretely. -/
def Pctr : Coupling CtrC CtrA := cell xC xA id * cell y2C yA (2 * ·)

/-- The coupling: the published values agree, beside the counters'. -/
def P : Coupling CtrC CtrA := obsAgree outC outA * Pctr

theorem indep₁ : Independent (both outC outA) (both xC xA) :=
  both_independent (independent_of_set_comm (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl)
    (independent_of_set_comm (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl)
theorem indep₂ : Independent (both outC outA) (both y2C yA) :=
  both_independent (independent_of_set_comm (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl)
    (independent_of_set_comm (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl)
theorem indep₃ : Independent (both xC xA) (both y2C yA) :=
  both_independent (independent_of_set_comm (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl)
    (independent_of_set_comm (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl)

/-- The coupling, read as equalities: the cells are independent. -/
theorem coupled_iff (c : CtrC) (a : CtrA) :
    (c, a) ∈ embed P ↔ c.out = a.out ∧ c.x = a.x ∧ c.y2 = 2 * a.y := by
  have e : P = obsAgree outC outA * cell xC xA id * cell y2C yA (2 * ·) := by
    rw [P, Pctr, sep_assoc]
  rw [e]
  exact ⟨fun h => of_mem_cells₃ h, fun ⟨h₁, h₂, h₃⟩ => mem_cells₃ indep₁ indep₂ indep₃ h₁ h₂ h₃⟩

/-! ### The simulation, piece by piece -/

/-- Bumping the first counter: under its own pair of cells alone. -/
theorem sim_x : LocalSim (cell xC xA id) incXC := LocalSim.cell id fun _ => rfl

/-- Adding two to the doubled counter, matched by bumping the abstract one: under its own pair. -/
theorem sim_y : LocalSim (cell y2C yA (2 * ·)) addYC :=
  LocalSim.cell (2 * ·) (g := (· + 1)) fun v => by omega

/-- Publishing reads both counters, so it is simulated under the whole coupling: the published
values move alike, and the counters' cells stay where they were. -/
theorem sim_pub : LocalSim P pubC := by
  rintro R c a c' - (hc : c' = outC.set c (c.x + c.y2 / 2))
  subst hc
  refine ⟨outA.set a (a.x + a.y), fun R' hR' => ?_⟩
  -- The values the coupling gives, beside the frame.
  obtain ⟨h₁, h₂, h₃⟩ := (coupled_iff c a).mp ((embed_mul_subset _ _ hR').1)
  -- Publishing is a write of the published pair, the rest a frame.
  have hk : c.x + c.y2 / 2 = a.x + a.y := by omega
  rw [P, sep_assoc] at hR' ⊢
  obtain ⟨u, hu⟩ := mem_embed_iSup_sep hR'
  have hw := (lensWrite_subset_slRel (both outC outA) (fun _ => (a.x + a.y, a.x + a.y)) (u, u)
    (show ((c, a), (outC.set c (c.x + c.y2 / 2), outA.set a (a.x + a.y))) ∈
      lensWrite (both outC outA) _ by rw [hk]; rfl)) _ hu
  exact embed_mono (sep_mono_left (le_iSup (fun v => both outC outA ↦ₐ (id v, v)) _)) hw

/-- **The whole simulation**: the counters' pieces combined by ownership, framed by the
published values; and publishing. -/
theorem sim : LocalSim P (incXC ∪ addYC ∪ pubC) := by
  refine LocalSim.union ?_ sim_pub
  rw [P, sep_comm]
  exact (sim_x.sep sim_y).frame _

/-! ### The refinement -/

/-- **The structure with a doubled counter implements the plain one**: whatever clients see of
the published sum, from a concrete state with its doubled counter even, they see of the abstract
structure. -/
theorem counters_implement :
    ⟪{c | c.y2 % 2 = 0} ▸ (progC : K CtrC)⟫ outC ≤ ⟪Set.univ ▸ (progA : K CtrA)⟫ outA := by
  dr_vcgen sim (embed P) using Set.univ, incXC ∪ addYC ∪ pubC
  -- Initially coupled: the abstract counter is half the doubled one.
  case hinit =>
    exact fun c (hc : c.y2 % 2 = 0) =>
      ⟨⟨c.x, c.y2 / 2, c.out⟩, (coupled_iff _ _).mpr ⟨rfl, rfl, show c.y2 = 2 * (c.y2 / 2) by omega⟩, rfl⟩
  -- The local simulation.
  case hsim =>
    intro c a c' h _ hc
    exact (sim.simObs (Q := Pctr)) c a c' h (obs_of_mem h) hc
  -- Changing the published values alike keeps the coupling: its shape says so.
  case hR => exact fun c a u h _ => set_obs_mem (Q := Pctr) h u
  -- Each concrete step between coupled states is the abstract step: the coupling read as
  -- equalities.
  all_goals
    rintro ⟨x, y2, o⟩ ⟨x', y, o'⟩ ⟨x₁, y2₁, o₁⟩ ⟨x₁', y₁, o₁'⟩ ⟨hs, ⟨hc, -⟩, hc', -⟩
    rw [coupled_iff] at hc hc'
    simp_all [incXC, addYC, pubC, incXA, incYA, pubA, lensWrite, xC, y2C, outC, xA, yA, outA]
    omega

end Showcase.SLCoupling
