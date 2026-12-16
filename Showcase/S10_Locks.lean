import RGAlgebra
import SepRG

/-!
# 10. A lock, in two styles

Two threads share a spinlock and two counters. Each takes the lock, bumps both counters, and
releases it. The lock keeps the counters equal whenever it is free, so after both threads they
are equal, though in between they are not.

* **The program** is ordinary code in `Comp` (S4): taking the lock is a compare-and-swap, one
  atomic step, retried until it succeeds; the rest are loads and stores.
* **The protocol** is a rely and a guarantee (S2). Thread `w` relies on the other keeping to the
  lock: while `w` holds it nothing changes, nobody takes it for `w`, and when it is free the
  counters are equal (`LockRely w`). It guarantees the same to the other (`LockGuar w`).
* **Partial correctness.** The other thread may hold the lock forever, and then this one spins
  forever, keeping to its guarantee. So the specifications say what holds *if* a thread ends
  (`Comp.RGPTriple`), and the spinning loop needs no variant.

A write to a counter keeps to the guarantee only while the thread holds the lock, and the
release only where the counters are equal: not from every state. A step is checked against the
guarantee from the states it can be taken in, those its precondition allows (Jones's rule), so
the guarantee may depend on the state, as a lock's does.

The two styles:

1. **Rely-guarantee.** The whole thread is proved at once by `rg_vcgen`, its assertions sets of
   states, its steps checked against the protocol.
2. **Separation logic.** The critical section is proved by ownership alone, as if it ran
   alone: owning both counters equal, it leaves them equal (S4). That it runs under the lock is
   one rule (`critical`): holding the lock, the other thread does nothing, so a section proved
   with no interference keeps to the protocol, given that it touches only the counters. This is
   concurrent separation logic's rule for a critical section, here a lemma: a triple run inside
   a set of states needs its rely and guarantee only from there (`Comp.RGPTriple.restrict`).
   `rg_vcgen` applies the same rule itself, calling the section by its specification from the
   phase where the lock is held (`worker_sl_vcgen`).

How the two relate, in the one algebra, is the last section: the same statement proved twice,
ownership as a rely and guarantee that do not change over time, and a lock's phases as where
the two meet.

Reading the statements: `Comp.RGPTriple r g P m Q` is the partial version of S4's
`Comp.RGTriple`: from a state in `P`, under rely `r`, `m` keeps to `g`, and if it ends, it ends
in `Q`; `x ↦ₐ v` says the counter `x` holds `v`, `*` is separating conjunction (S1), `embed` takes
an assertion to the states it describes.
-/

namespace Showcase.Locks

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra SepRG SepAlg Optics PointedResource

/-! ### The state and the protocol -/

/-- The two threads. -/
inductive Who
  | left
  | right
  deriving DecidableEq

/-- The other thread. -/
def Who.other : Who → Who
  | .left => .right
  | .right => .left

@[simp] theorem Who.other_ne (w : Who) : w.other ≠ w := by cases w <;> decide

@[simp] theorem Who.ne_other (w : Who) : w ≠ w.other := (Who.other_ne w).symm

/-- The lock, free or held by a thread, and the two counters it protects. -/
structure Shared where
  lock : Option Who
  x : ℕ
  y : ℕ

/-- The lock. -/
abbrev lockL : LawfulLens Shared (Option Who) :=
  { get := Shared.lock, set := fun s v => { s with lock := v },
    get_set := fun _ _ => rfl, set_get := fun _ => rfl, set_set := fun _ _ _ => rfl }

/-- The first counter. -/
abbrev xL : LawfulLens Shared ℕ :=
  { get := Shared.x, set := fun s v => { s with x := v },
    get_set := fun _ _ => rfl, set_get := fun _ => rfl, set_set := fun _ _ _ => rfl }

/-- The second counter. -/
abbrev yL : LawfulLens Shared ℕ :=
  { get := Shared.y, set := fun s v => { s with y := v },
    get_set := fun _ _ => rfl, set_get := fun _ => rfl, set_set := fun _ _ _ => rfl }

/-- The lock's invariant: when it is free, the counters are equal. -/
def Inv (s : Shared) : Prop := s.lock = none → s.x = s.y

/-- What thread `w` relies on: while it holds the lock nothing changes, nobody else takes the
lock for it, and the invariant is kept. -/
def LockRely (w : Who) : Set (Shared × Shared) :=
  {p | (p.1.lock = some w → p.2 = p.1) ∧ (p.1.lock ≠ some w → p.2.lock ≠ some w) ∧
    (Inv p.1 → Inv p.2)}

/-- What thread `w` guarantees: what the other relies on. -/
def LockGuar (w : Who) : Set (Shared × Shared) := LockRely w.other

instance (w : Who) : SetRel.IsRefl (LockRely w) := ⟨fun _ => ⟨fun _ => rfl, id, id⟩⟩

instance (w : Who) : SetRel.IsTrans (LockRely w) :=
  ⟨fun _ _ _ ⟨e₁, l₁, i₁⟩ ⟨e₂, l₂, i₂⟩ => by
    dsimp only at *
    refine ⟨fun h => ?_, fun h => l₂ (l₁ h), fun h => i₂ (i₁ h)⟩
    obtain rfl := e₁ h
    exact e₂ h⟩

instance (w : Who) : SetRel.IsRefl (LockGuar w) := inferInstanceAs (SetRel.IsRefl (LockRely _))

/-- Close a condition about the protocol: unfold it, and search. -/
macro "protocol" : tactic => `(tactic| (
  (try simp only [LockRely, LockGuar, Inv, mem_lensWrite, Set.mem_ofPred_eq,
    SetRel.mem_comp] at *)
  grind (splits := 30) [Who.other_ne]))

/-! ### The program -/

section Program

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set Shared)] [SyncSteps C Shared]

/-- Take the lock if it is free, in one atomic step (compare-and-swap); say whether it was. -/
noncomputable def tryLock (w : Who) : Comp C Bool :=
  Comp.atomic fun s => if s.lock = none then (true, { s with lock := some w }) else (false, s)

/-- Spin until the lock is taken. -/
noncomputable def acquire (w : Who) : Comp C Unit := do
  repeat
    if ← tryLock w then break

/-- Release the lock. -/
noncomputable def release : Comp C Unit := store lockL none

/-- The critical section: bump both counters. -/
noncomputable def bumpBoth : Comp C Unit := do
  let a ← load xL
  store xL (a + 1)
  let b ← load yL
  store yL (b + 1)

/-- A thread: take the lock, bump both counters, release it. -/
noncomputable def worker (w : Who) : Comp C Unit := do
  acquire w
  bumpBoth
  release

end Program

/-! ## 1. Rely-guarantee

The thread's assertions are sets of states, and `rg_vcgen` checks each step against the
protocol from the states its precondition allows: the writes where the thread holds the lock,
the release where the counters are equal. The loop is annotated with what the rest of it does:
from the invariant, not holding the lock, it ends holding the lock with the counters equal. -/

section RelyGuarantee

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set Shared)] [SyncSteps C Shared]

/-- From the invariant, not holding the lock, a thread ends in the same, if it ends. -/
theorem worker_rg (w : Who) :
    Comp.RGPTriple (LockRely w) (LockGuar w) {s | Inv s ∧ s.lock ≠ some w}
      (worker w : Comp C Unit) fun _ => {s | Inv s ∧ s.lock ≠ some w} := by
  unfold worker acquire tryLock bumpBoth release
  rg_vcgen [fun _ _ => rgp (LockRely w) (LockGuar w)
    {p | Inv p.1 ∧ p.1.lock ≠ some w → p.2.lock = some w ∧ p.2.x = p.2.y}] with protocol

/-- Both threads, from the lock free and the counters equal: if both end, the lock is free and
the counters equal. Each relies on the other's guarantee (`Comp.RGPTriple.par`). -/
theorem both_rg :
    Comp.RGPTriple (Set.diagonal Shared) Set.univ {s | s.lock = none ∧ s.x = s.y}
      (Comp.par (worker .left) (worker .right) : Comp C (Unit × Unit))
      fun _ => {s | s.lock = none ∧ s.x = s.y} := by
  have h := Comp.RGPTriple.par (worker_rg (C := C) .left) (worker_rg .right)
    (Set.union_subset (diagonal_subset _) subset_rfl)
    (Set.union_subset (diagonal_subset _) subset_rfl) (Set.subset_univ _)
  refine Comp.STriple.conseq ?_ (fun _ => rgp_mono ?_) h
  · rintro ⟨_ | _, x, y⟩ ⟨hl, hx⟩ <;> simp_all [Inv]
  · rintro ⟨_, ⟨l, x, y⟩⟩ ⟨⟨hi, hl⟩, -, hr⟩
    change l = none → x = y at hi
    change l ≠ some .left at hl
    change l ≠ some .right at hr
    obtain _ | _ | _ := l <;> simp_all

end RelyGuarantee

/-! ## 2. Separation logic

The critical section owns the counters and nothing else. Its specification is the one S4 would
give it with no lock in sight: from both counters at `a`, beside any frame, both end at `a + 1`,
with no interference, changing only the counters. -/

section SepLogic

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set Shared)] [SyncSteps C Shared]

/-- What the critical section does to the state: change the counters, any way. -/
abbrev Counters : Set (Shared × Shared) := lensMoves xL anyMove ∪ lensMoves yL anyMove

/-- The critical section, by ownership, as if alone. -/
@[rg_spec] theorem bumpBoth_sl (a : ℕ) :
    ∀ R, Comp.RGTriple (Set.diagonal Shared) Counters (embed ((xL ↦ₐ a) * (yL ↦ₐ a) * R))
      (bumpBoth : Comp C Unit) fun _ => embed ((xL ↦ₐ (a + 1)) * (yL ↦ₐ (a + 1)) * R) := by
  unfold bumpBoth
  rg_vcgen

/-- The counters are separate. -/
theorem xL_yL_independent : LensRes.Independent xL yL := fun _ _ _ => rfl

/-! ### The phase where the lock is held

While `w` holds the lock, the protocol is ownership of the counters: the other thread does
nothing, which is the rely of a section proved with no interference, and changing only the
counters keeps to the guarantee. The three facts below say so, for the steps from where `w` holds
the lock; nothing is claimed of the other steps. -/

/-- `w` holds the lock. -/
def Held (w : Who) : Set Shared := {s | s.lock = some w}

/-- Changing only the counters keeps the lock held. -/
theorem held_stable (w : Who) : Stable (Held w) (Set.diagonal Shared ∪ Counters) := by
  rintro ⟨s, t⟩ h (hs : s.lock = some w)
  rcases h with h | ⟨v, -, h⟩ | ⟨v, -, h⟩
  · exact (show s = t from h) ▸ hs
  all_goals
    change t = _ at h
    rw [h]
    exact hs

/-- From where `w` holds the lock, the protocol's rely is no interference. -/
theorem held_rely (w : Who) : ∀ x ∈ LockRely w, x.1 ∈ Held w → x ∈ Set.diagonal Shared := by
  rintro ⟨s, t⟩ ⟨e, -, -⟩ (hs : s.lock = some w)
  exact (e hs).symm

/-- From where `w` holds the lock, changing only the counters keeps to the protocol. -/
theorem held_guar (w : Who) : ∀ x ∈ Counters, x.1 ∈ Held w → x ∈ LockGuar w := by
  rintro ⟨s, t⟩ h (hs : s.lock = some w)
  rcases h with ⟨v, -, h⟩ | ⟨v, -, h⟩ <;>
  · dsimp only at h
    subst h
    simp [LockGuar, LockRely, Inv, hs]

/-- A specification of the counters in separation logic, at the frame `⊤`, which every state
satisfies: a triple about the counters' values alone. -/
theorem at_top {body : Comp C Unit}
    (h : ∀ a, ∀ R, Comp.RGTriple (Set.diagonal Shared) Counters
      (embed ((xL ↦ₐ a) * (yL ↦ₐ a) * R)) body
      fun _ => embed ((xL ↦ₐ (a + 1)) * (yL ↦ₐ (a + 1)) * R)) (a : ℕ) :
    Comp.RGTriple (Set.diagonal Shared) Counters {s | s.x = a ∧ s.y = a} body
      fun _ => {s | s.x = a + 1 ∧ s.y = a + 1} := by
  have := h a ⊤
  rwa [embed_sep_top, embed_sep_top, embed_pt_sep xL_yL_independent,
    embed_pt_sep xL_yL_independent] at this

/-- The lock rule, for a section owning the counters: proved with no interference, keeping the
counters equal and touching nothing else, it keeps them equal under the lock. Its runs stay
where `w` holds the lock (`held_stable`), and from there the protocol is the section's own rely
and guarantee (`held_rely`, `held_guar`), so the protocol may replace them
(`Comp.RGPTriple.restrict`). -/
theorem critical (w : Who) (body : Comp C Unit)
    (h : ∀ a, ∀ R, Comp.RGTriple (Set.diagonal Shared) Counters
      (embed ((xL ↦ₐ a) * (yL ↦ₐ a) * R)) body
      fun _ => embed ((xL ↦ₐ (a + 1)) * (yL ↦ₐ (a + 1)) * R)) :
    Comp.RGPTriple (LockRely w) (LockGuar w) {s | s.lock = some w ∧ s.x = s.y} body
      fun _ => {s | s.lock = some w ∧ s.x = s.y} := by
  -- With no interference, from the lock held and the counters equal, the same.
  have ht : Comp.RGTriple (Set.diagonal Shared) Counters {s | s.lock = some w ∧ s.x = s.y} body
      fun _ => {s | s.lock = some w ∧ s.x = s.y} := by
    refine (Comp.RGTriple.pre_iUnion (p := fun a =>
      {s : Shared | s.x = a ∧ s.y = a} ∩ Held w) fun a => ?_).conseq ?_ fun _ => subset_rfl
    · refine ((at_top h a).inv (held_stable w)).conseq subset_rfl fun _ s hs => ?_
      obtain ⟨⟨hx, hy⟩, hl⟩ := hs
      exact ⟨hl, hx.trans hy.symm⟩
    · exact fun s hs => Set.mem_iUnion.mpr ⟨s.x, ⟨rfl, hs.2.symm⟩, hs.1⟩
  exact (Comp.RGPTriple.of_rgTriple ht).restrict (fun _ h => h.1) (held_stable w) (held_rely w)
    (held_guar w)

/-- Acquiring: from the invariant, not holding the lock, it ends holding the lock with the
counters equal. -/
theorem acquire_rg (w : Who) :
    Comp.RGPTriple (LockRely w) (LockGuar w) {s | Inv s ∧ s.lock ≠ some w}
      (acquire w : Comp C Unit) fun _ => {s | s.lock = some w ∧ s.x = s.y} := by
  unfold acquire tryLock
  rg_vcgen [fun _ _ => rgp (LockRely w) (LockGuar w)
    {p | Inv p.1 ∧ p.1.lock ≠ some w → p.2.lock = some w ∧ p.2.x = p.2.y}] with protocol

/-- Releasing: holding the lock with the counters equal, it ends with the invariant, not holding
the lock. -/
theorem release_rg (w : Who) :
    Comp.RGPTriple (LockRely w) (LockGuar w) {s | s.lock = some w ∧ s.x = s.y}
      (release : Comp C Unit) fun _ => {s | Inv s ∧ s.lock ≠ some w} := by
  unfold release
  rg_vcgen with protocol

/-- The thread, as concurrent separation logic would prove it: acquire, the critical section by
its specification in separation logic under the lock rule, release. -/
theorem worker_sl (w : Who) :
    Comp.RGPTriple (LockRely w) (LockGuar w) {s | Inv s ∧ s.lock ≠ some w}
      (worker w : Comp C Unit) fun _ => {s | Inv s ∧ s.lock ≠ some w} :=
  (acquire_rg w).bind fun _ => (critical w bumpBoth bumpBoth_sl).bind fun _ => release_rg w

/-! ### The same, in one `rg_vcgen` call

`rg_vcgen` takes the critical section by its separation-logic specification (`bumpBoth_sl`,
registered). Its rely, no interference, and its guarantee, the counters, fit the protocol only
where `w` holds the lock, so the call is made from that phase: a set its rely and guarantee keep,
here given as a hypothesis (`held_stable`). `rg_vcgen` then asks that the lock be held before the
call, and that the rely and guarantee fit on steps from there (`held_rely`, `held_guar`): the
lock rule, applied by the tactic. The call's frame is `⊤`; the phase carries the lock across it. -/

/-- The thread in one `rg_vcgen` call, the critical section by its specification. -/
theorem worker_sl_vcgen (w : Who) :
    Comp.RGPTriple (LockRely w) (LockGuar w) {s | Inv s ∧ s.lock ≠ some w}
      (worker w : Comp C Unit) fun _ => {s | Inv s ∧ s.lock ≠ some w} := by
  have := held_stable w
  unfold worker acquire tryLock release
  rg_vcgen [fun _ _ => rgp (LockRely w) (LockGuar w)
    {p | Inv p.1 ∧ p.1.lock ≠ some w → p.2.lock = some w ∧ p.2.x = p.2.y}]
  case rely => exact held_rely w
  case guar => exact held_guar w
  case vc =>
    refine fun s hs y hy => ⟨?_, y.x, ⊤, ?_⟩
    all_goals try simp only [Held, embed_sep_top, embed_pt_sep xL_yL_independent,
      Set.mem_ofPred_eq]
    all_goals protocol
  all_goals protocol

end SepLogic

/-! ## 3. How the two relate

The two styles are not two logics: both prove refinements in the one algebra, and the thread's
two proofs prove the same statement (`WorkerSpec`). What differs is where the rely and the
guarantee come from.

* **In separation logic they come from ownership.** A specification is a family of triples, one
  for each frame `R`, relying on the environment keeping `R` (`frameRely`). At the frame `⊤`,
  which every state satisfies, the family's member is a plain rely-guarantee triple, about the
  values of what is owned (`at_top`), its rely the rely itself (`frameRely_top`). A thread relies
  on nobody touching what it owns, and guarantees touching nothing else; and threads owning
  separate parts keep to each other's relies by that separation, so interference is never
  written down.
* **In rely-guarantee they are written down**, as relations, which may depend on the state. A
  lock's do: who may change the counters depends on who holds the lock. Ownership that changes
  over time is beyond a fixed footprint, and a rely-guarantee proof takes it directly (S10's
  first proof, and `bumpBoth_rg` below).
* **Between them, phases.** Within a phase ownership is fixed: while `w` holds the lock the
  protocol is the footprint's rely and guarantee (`held_rely`, `held_guar`). Restricting a
  triple to the states of a phase (`Comp.RGPTriple.restrict`) carries a footprint proof into the
  protocol; with the lock's invariant turned into ownership of the counters and back, that is
  concurrent separation logic's rule for a critical section (`critical`).

The other way round, a rely-guarantee triple is a separation-logic one only given a footprint:
the frame rule needs the frame to survive the environment, which is what `frameRely` asks.
-/

section Relating

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set Shared)] [SyncSteps C Shared]

/-- The statement both styles prove of a thread. -/
abbrev WorkerSpec (C : Type*) [RelyGuaranteeAlgebra C] [Tests C (Set Shared)]
    [SyncSteps C Shared] (w : Who) : Prop :=
  Comp.RGPTriple (LockRely w) (LockGuar w) {s | Inv s ∧ s.lock ≠ some w}
    (worker w : Comp C Unit) fun _ => {s | Inv s ∧ s.lock ≠ some w}

example (w : Who) : WorkerSpec C w := worker_rg w

example (w : Who) : WorkerSpec C w := worker_sl w

example (w : Who) : WorkerSpec C w := worker_sl_vcgen w

/-- The critical section's separation-logic specification at the frame `⊤`: a plain triple. -/
example (a : ℕ) :
    Comp.RGTriple (Set.diagonal Shared) Counters {s | s.x = a ∧ s.y = a} (bumpBoth : Comp C Unit)
      fun _ => {s | s.x = a + 1 ∧ s.y = a + 1} :=
  at_top bumpBoth_sl a

/-- At the frame `⊤` the rely is the rely itself: every environment keeps `⊤`. -/
example (r : Set (Shared × Shared)) : frameRely r (⊤ : Assertion (closedResource Shared)) = r :=
  frameRely_top

/-- The critical section in the rely-guarantee style, directly under the protocol. -/
theorem bumpBoth_rg (w : Who) :
    Comp.RGPTriple (LockRely w) (LockGuar w) {s | s.lock = some w ∧ s.x = s.y}
      (bumpBoth : Comp C Unit) fun _ => {s | s.lock = some w ∧ s.x = s.y} := by
  unfold bumpBoth
  rg_vcgen with protocol

/-- The same statement, from its separation-logic specification by the lock rule. -/
example (w : Who) :
    Comp.RGPTriple (LockRely w) (LockGuar w) {s | s.lock = some w ∧ s.x = s.y}
      (bumpBoth : Comp C Unit) fun _ => {s | s.lock = some w ∧ s.x = s.y} :=
  critical w bumpBoth bumpBoth_sl

end Relating

end Showcase.Locks
