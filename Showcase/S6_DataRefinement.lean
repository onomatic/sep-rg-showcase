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
3. **A forward simulation, program against program, with assertions**: sequence numbers
   implement an append-only log. The coupling relates one count to many logs, so a concrete
   step is matched by the abstract step the simulation chooses, and the abstract program need
   abort only where the concrete one does.
-/

namespace Showcase.DataRefinement

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Optics

set_option linter.unusedSectionVars false

/-! `K σ` below is a command algebra for each state type `σ`, with the maps between them that
relate concrete and abstract states (`Presheaf`, S3). -/

variable {K : Type → Type} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K] [∀ σ, InfiniteSync (K σ) σ]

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

omit [Presheaf K] [∀ σ, InfiniteSync (K σ) σ] in
@[rg_spec] theorem incL_le : (incL : Comp (K (ℕ × ℕ)) Unit) ≤
    Comp.spec fun _ => rgt fstFix sndFix {x | x.2.1 = x.1.1 + 1} := by
  rg_vcgen with rg_auto [fstFix, sndFix]

omit [Presheaf K] [∀ σ, InfiniteSync (K σ) σ] in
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

/-! ## 3. Sequence numbers implement an append-only log

The abstract service keeps a log and, on each request, appends an entry and publishes the log's
length; it refuses (aborts) once the log is full. The concrete one keeps only a counter, bumps
it and publishes it, with the same check. The coupling, the count is the log's length, relates
one counter to many logs, so there is no retrieve function from concrete to abstract states.

Coupled refinement step by step (`CoupledRef`) would ask every coupled abstract move to be an
append, and a move from one log to another of the next length need not be. A forward simulation
chooses the move (`G`): the abstract state appends an entry. Only the runs so chosen are compared
(`CoupledRefS`), the check by the check, failing together (`CoupledRefS.assert_le`), and the
step by the step. With the concrete program split into what it does without aborting and where
it aborts (`AbortSplit`), that gives the refinement of the blocks
(`Implements.of_coupledRefS`). -/

section SequenceNumbers

variable [∀ σ, Subsystems (K σ) σ]

structure SeqC where
  n : ℕ
  out : ℕ

structure LogA where
  log : List ℕ
  out : ℕ

instance : Nonempty SeqC := ⟨⟨0, 0⟩⟩
instance : Nonempty LogA := ⟨⟨[], 0⟩⟩

/-- What clients see: the published number. -/
def outS : LawfulLens SeqC ℕ where
  get s := s.out
  set s v := { s with out := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

def outL : LawfulLens LogA ℕ where
  get s := s.out
  set s v := { s with out := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The coupling: the count is the log's length. -/
def Len : Set (SeqC × LogA) := {x | x.1.n = x.2.log.length}

/-- Concrete: bump the counter and publish it. -/
def bump : Set (SeqC × SeqC) := {x | x.2.n = x.1.n + 1 ∧ x.2.out = x.2.n}

/-- Abstract: append an entry and publish the length. -/
def append : Set (LogA × LogA) := {x | (∃ e, x.2.log = x.1.log ++ [e]) ∧ x.2.out = x.2.log.length}

/-- The simulation's moves: the abstract state appends an entry. -/
def appends : Set ((SeqC × LogA) × (SeqC × LogA)) := {p | ∃ e, p.2.2.log = p.1.2.log ++ [e]}

/-- Concrete service: while not full, bump. -/
noncomputable def issueC (cap : ℕ) : K SeqC :=
  iter (assert {s | s.n < cap} ⨾ atom bump Set.univ)

/-- Abstract service: while not full, append. -/
noncomputable def issueA (cap : ℕ) : K LogA :=
  iter (assert {s | s.log.length < cap} ⨾ atom append Set.univ)

theorem issue_implements (cap : ℕ) :
    Implements outS {s | s.n = 0} (issueC cap : K SeqC) outL {s | s.log = []} (issueA cap) := by
  refine Implements.of_coupledRefS outS outL Len appends (gD := bump) (fun _ _ _ h _ => h)
    ?hinit ((AbortSplit.assert SeqC _).seq (AbortSplit.self _)).iter ?hn ?ha ?hsim ?h
  -- Initially coupled: the empty log.
  case hinit =>
    rintro c (hc : c.n = 0)
    exact ⟨⟨[], c.out⟩, rfl, hc, rfl⟩
  -- Without aborting, and before aborting, the service only bumps.
  case hn =>
    rw [guar_eq_iter]
    exact iter_mono (test_seq_le _ _)
  case ha =>
    rw [guar_eq_iter]
    calc _ ≤ iter (atom bump Set.univ) ⨾ (nil : K SeqC) := by
          refine seq_mono (iter_mono (test_seq_le _ _)) (sup_le (test_le_nil _) ?_)
          exact (seq_mono_right _ bot_le).trans ((seq_nil _).le.trans (test_le_nil _))
      _ = _ := seq_nil _
  -- The simulation: each bump is matched by appending an entry.
  case hsim =>
    rintro c a c' (h : c.n = a.log.length) (ho : c.out = a.out) ⟨(h₁ : c'.n = c.n + 1), -⟩
    refine ⟨⟨a.log ++ [0], c'.out⟩, ?_, rfl, 0, rfl⟩
    change c'.n = (a.log ++ [0]).length
    rw [List.length_append, List.length_singleton, h₁, h]
  -- Program against program, along the simulation: the checks fail together, and a bump is an
  -- append.
  case h =>
    refine ((CoupledRefS.assert_le ?_).seq
      (CoupledRefS.atom (rc := Set.univ) (ra := Set.univ) ?_ fun _ _ => trivial)).iter
    · rintro ⟨c, a⟩ ⟨(h : c.n = a.log.length), -⟩ (hl : a.log.length < cap)
      change c.n < cap
      omega
    · rintro ⟨⟨c, a⟩, ⟨c', a'⟩⟩ ⟨⟨⟨h₁, h₂⟩, ⟨-, -⟩, ⟨(h' : c'.n = a'.log.length), (ho : c'.out = a'.out)⟩⟩,
        e, he⟩
      exact ⟨⟨e, he⟩, by rw [← ho, h₂, h']⟩

end SequenceNumbers

end Showcase.DataRefinement
