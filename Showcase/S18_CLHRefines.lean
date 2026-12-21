import RGAlgebra
import Obs
import Showcase.S16_CLH

/-!
# 18. The CLH lock refines the abstract queue lock

The abstract queue lock of `RG_Locks.Lock_Abstract_Queue` (AFP): each thread appends itself to a
queue, spins until it is at the head, and removes itself. The CLH lock (S16) keeps the same queue
as ghost state. Under the coupling that the abstract queue is that ghost queue (`Q`), CLH's steps
refine the abstract lock's, step by step: the one that changes the queue as the abstract step
does, the others idling around it (`RGAlgebra.CoupledRef.pstep`, `pstep_idle`).

* `release_refines`, `enqueue_refines`: releasing, and joining the queue, refine the abstract
  steps, under `Q` alone.
* `spin_refines`: CLH's spin refines the abstract spin, test by test, under `Q` strengthened by
  the invariant and the thread being queued (`QSpin`): only there do "the predecessor's node is
  free" and "at the head" agree.

* `spin_phase`: the spin, from a state where the thread is queued, refines the abstract spin under
  `Q` with the invariant alone, along the rely as the environment: being queued is a phase the
  spin's own steps and the rely keep (`RGAlgebra.CoupledRefS.phase`).

* `acquire_refines`: acquiring refines the abstract acquire, with a test that the thread is queued
  between joining and spinning.
* `workerC_refines`: **a whole CLH thread**, acquiring and releasing forever, refines an abstract
  queue-lock thread, under `Q` with the invariant, along CLH's rely, with no test inserted: the
  swap's step itself lands where the thread is queued, so the phase starts right after it.

* `workerC'_refines`: the same, for the thread in the shape it runs in as a `Comp` program
  (`workerC'_le_run`), so that S16's contract for it applies (`thread_guar`).
* `clh_refines`: **`N` CLH threads in parallel** refine `N` abstract queue-lock threads, under `Q`
  with the invariant, with nothing else running. Each thread is refined along its own rely, and
  its guarantee (S16) is within the others' relies, so the rely-guarantee rule for coupled
  refinement (`RGAlgebra.CoupledRefS.par_rg`) composes them, one thread at a time
  (`sys_refines`). It holds for any two-thread algebra of the labelled kind (`D`).

* `clh_implements`: **the closed system**. Run from its start with nothing else running, what is
  observed of `N` CLH threads through the ghost queue is something `N` abstract threads do. The
  runs stay coupled since the coupling holds at the start (S16's `init_pre`) and the threads'
  guarantees keep the invariant (`RGAlgebra.ImplementsE.of_coupledRefS_rg`).
* `clh_implements_runs`: the same over runs, the library's semantics, where every law used is an
  instance.
-/

namespace Showcase.CLHRefines

open RGAlgebra SeqAlgebra Presheaf Showcase.CLH

variable {K : Type → Type} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K]

/-- The coupling: the abstract queue is CLH's ghost queue. -/
def Q : Set (St × List ℕ) := {p | p.2 = p.1.queue}

theorem Q_functional : ∀ c a a', (c, a) ∈ Q → (c, a') ∈ Q → a = a' :=
  fun _ _ _ h h' => h.trans h'.symm

/-- The graph of a state update. -/
def graph {σ : Type} (f : σ → σ) : Set (σ × σ) := {x | x.2 = f x.1}

/-- A step that leaves the queue alone refines idling. -/
theorem idle_of_queue {R : Set (St × List ℕ)} (hR : R ⊆ Q) {f : St → St}
    (hf : ∀ s, (f s).queue = s.queue) :
    (RGAlgebra.pstep (graph f) : K St) ≤[R] (RGAlgebra.idle : K (List ℕ)) :=
  CoupledRef.pstep_idle (fun c a a' h h' => Q_functional c a a' (hR h) (hR h'))
    fun c c' a a' (h : c' = f c) ha ha' => by
      rw [show a = c.queue from hR ha, show a' = c'.queue from hR ha', h, hf]

/-- A step that moves the queue by `g` refines the abstract step `g`. -/
theorem step_of_queue {R : Set (St × List ℕ)} (hR : R ⊆ Q) {f : St → St}
    {g : List ℕ → List ℕ} (hf : ∀ s, (f s).queue = g s.queue) :
    (RGAlgebra.pstep (graph f) : K St) ≤[R] (RGAlgebra.pstep (graph g) : K (List ℕ)) :=
  CoupledRef.pstep (fun c a a' h h' => Q_functional c a a' (hR h) (hR h'))
    fun c c' a a' (h : c' = f c) ha ha' => by
      change a' = g a
      rw [show a = c.queue from hR ha, show a' = c'.queue from hR ha', h, hf]

omit [Presheaf K] in
/-- A padded step absorbs idling after it. -/
theorem pstep_seq_idle {σ : Type} (w : Set (σ × σ)) :
    (RGAlgebra.pstep w ⨾ RGAlgebra.idle : K σ) = RGAlgebra.pstep w := by
  rw [RGAlgebra.pstep, SeqAlgebra.seq_assoc, idle_seq_idle]

omit [Presheaf K] in
/-- A padded step absorbs idling before it. -/
theorem idle_seq_pstep {σ : Type} (w : Set (σ × σ)) :
    (RGAlgebra.idle ⨾ RGAlgebra.pstep w : K σ) = RGAlgebra.pstep w := by
  rw [RGAlgebra.pstep, ← SeqAlgebra.seq_assoc, ← SeqAlgebra.seq_assoc, idle_seq_idle]

/-- **Releasing** (`rel_code`) refines the abstract release, `queue := tl queue`: handing over
moves the queue as it does, and taking the predecessor's node idles. -/
theorem release_refines {R : Set (St × List ℕ)} (hR : R ⊆ Q) (i : ℕ) :
    (RGAlgebra.pstep (graph (handOver i)) ⨾ RGAlgebra.pstep (graph (takePrev i)) : K St) ≤[R]
      (RGAlgebra.pstep (graph List.tail) : K (List ℕ)) := by
  rw [← pstep_seq_idle (graph List.tail)]
  exact (step_of_queue hR (f := handOver i) (g := List.tail) fun _ => rfl).seq
    (idle_of_queue hR (f := takePrev i) fun _ => rfl)

/-- **Joining the queue** (the first three steps of `acq_code`) refines the abstract
`queue := queue @ [i]`: marking the own node and keeping the predecessor idle, and the swap moves
the queue as it does. -/
theorem enqueue_refines {R : Set (St × List ℕ)} (hR : R ⊆ Q) (i : ℕ) :
    (RGAlgebra.pstep (graph (markWaiting i)) ⨾ RGAlgebra.pstep (graph (enqueue i)) ⨾
        RGAlgebra.pstep (graph (keepPrev i)) : K St) ≤[R]
      (RGAlgebra.pstep (graph (· ++ [i])) : K (List ℕ)) := by
  rw [← pstep_seq_idle (graph (· ++ [i])), ← idle_seq_pstep (graph (· ++ [i]))]
  exact ((idle_of_queue hR (f := markWaiting i) fun _ => rfl).seq
    (step_of_queue hR (f := enqueue i) (g := (· ++ [i])) fun _ => rfl)).seq
    (idle_of_queue hR (f := keepPrev i) fun _ => rfl)

/-! ### The spin

A spin loop's command: failing tests, each a stuttering step where the condition does not hold,
then a passing one. CLH spins until its predecessor's node is free, the abstract lock until it is
at the head. Where the invariant holds and the thread is queued, the two tests agree, so the
loops refine each other test by test, under the coupling strengthened by those facts. -/

/-- A test of `c` with outcome `b`: a stuttering step where `c` is `b`. -/
def testRel {σ : Type} (c : σ → Bool) (b : Bool) : Set (σ × σ) := {x | x.2 = x.1 ∧ c x.1 = b}

/-- Spinning until `c` holds, as a command. -/
def spinCmd {σ : Type} (c : σ → Bool) : K σ :=
  iter (RGAlgebra.pstep (testRel c false)) ⨾ RGAlgebra.pstep (testRel c true)

/-- CLH's test: the predecessor's node is free. -/
def predFree (i : ℕ) (s : St) : Bool := !(s.heap (s.prev i)).wait

/-- The abstract lock's test: at the head of the queue. -/
def atHead (i : ℕ) (q : List ℕ) : Bool := decide (q.head? = some i)

/-- The coupling, with CLH's invariant. -/
def QInv (N : ℕ) : Set (St × List ℕ) := {p | p ∈ Q ∧ p.1 ∈ Invar N}

/-- Thread `i` is queued. -/
def Queued (i : ℕ) : Set St := {s | i ∈ s.queue}

/-- The coupling, strengthened during the spin: the thread is queued. -/
def QSpin (N i : ℕ) : Set (St × List ℕ) := {p | p ∈ QInv N ∧ p.1 ∈ Queued i}

/-- Where the invariant holds and the thread is queued, its predecessor's node is free exactly
when it is at the head (`in_queue_not_wait_is_head`, and the head's predecessor being the spare
node, which is free). -/
theorem predFree_iff {N i : ℕ} {s : St} (hI : s ∈ Invar N) (hi : i ∈ s.queue) :
    predFree i s = atHead i s.queue := by
  have := atHead_of_not_wait N hI hi
  have := fun t => prev_head (i := i) (t := t) hI.1
  have := hI.2.1
  simp only [predFree, atHead, Queue.AtHead] at *
  grind [List.head?_eq_some_iff]

/-- **Spinning** (`WHILE wait (heap (prev i)) DO SKIP OD`) refines the abstract spin
(`WHILE hd queue ≠ i DO SKIP OD`), test by test, where the invariant holds and the thread is
queued. -/
theorem spin_refines (N i : ℕ) :
    (spinCmd (predFree i) : K St) ≤[QSpin N i] (spinCmd (atHead i) : K (List ℕ)) := by
  have hR : ∀ c a a', (c, a) ∈ QSpin N i → (c, a') ∈ QSpin N i → a = a' :=
    fun _ _ _ h h' => h.1.1.trans h'.1.1.symm
  have hw : ∀ b, ∀ c c' a a', (c, c') ∈ testRel (predFree i) b → (c, a) ∈ QSpin N i →
      (c', a') ∈ QSpin N i → (a, a') ∈ testRel (atHead i) b := by
    rintro b c c' a a' ⟨hcc, hb⟩ ⟨⟨ha, hI⟩, hi⟩ ⟨⟨ha', -⟩, -⟩
    have := predFree_iff hI hi
    simp only [testRel, Q, Queued, Set.mem_ofPred_eq] at *
    grind
  exact (CoupledRef.iter (CoupledRef.pstep hR (hw false))).seq (CoupledRef.pstep hR (hw true))

/-! ### The spin as a phase

The thread is queued throughout the spin: its own steps only test, and the others keep to its
rely, whose queue contract leaves it queued. So the spin refines the abstract spin under the
coupling with the invariant alone, along any simulation and the rely as the environment, from a
state where the thread is queued (`RGAlgebra.CoupledRefS.phase`). -/

/-- Thread `i`'s environment on coupled pairs: its rely. -/
def EnvI (N i : ℕ) : Set ((St × List ℕ) × (St × List ℕ)) := {x | (x.1.1, x.2.1) ∈ Rely N i}

omit [Presheaf K] in
/-- The spin only stutters. -/
theorem spinCmd_le_guar {σ : Type} (c : σ → Bool) :
    (spinCmd c : K σ) ≤ guar (Set.diagonal σ) := by
  have hsub : ∀ b, Set.diagonal σ ∪ testRel c b ⊆ Set.diagonal σ :=
    fun b => Set.union_subset subset_rfl fun x hx => hx.1.symm
  exact (seq_mono (iter_pstep_le_guar (hsub false))
    ((pstep_le_guar _).trans (guar_mono (hsub true)))).trans (guar_seq_guar _)

/-- **Spinning, from a state where the thread is queued, refines the abstract spin**, under the
coupling with the invariant, along the rely. -/
theorem spin_phase [∀ σ, InfiniteSync (K σ) σ] (N i : ℕ) {G : Set ((St × List ℕ) × (St × List ℕ))} :
    (τ (Queued i) ⨾ spinCmd (predFree i) : K St) ≤[QInv N; G, EnvI N i]
      (spinCmd (atHead i) : K (List ℕ)) :=
  CoupledRefS.phase (spinCmd_le_guar _) (fun x (hx : x.1 = x.2) h => hx ▸ h)
    (fun _ hx _ _ h => hx.1.2.2.2.2.1.1.mp h) (CoupledRefS.of_coupledRef (spin_refines N i))

/-- **Acquiring** (`acq_code`) refines the abstract acquire, `queue := queue @ [i]` then spinning
until at the head, under the coupling with the invariant, along the rely: joining the queue step
by step, then the spin as a phase, entered where the thread is queued. -/
theorem acquire_refines [∀ σ, InfiniteSync (K σ) σ] [∀ σ, Subsystems (K σ) σ] (N i : ℕ)
    {G : Set ((St × List ℕ) × (St × List ℕ))} :
    ((RGAlgebra.pstep (graph (markWaiting i)) ⨾ RGAlgebra.pstep (graph (enqueue i)) ⨾
        RGAlgebra.pstep (graph (keepPrev i))) ⨾ (τ (Queued i) ⨾ spinCmd (predFree i)) : K St)
      ≤[QInv N; G, EnvI N i]
      (RGAlgebra.pstep (graph (· ++ [i])) ⨾ spinCmd (atHead i) : K (List ℕ)) :=
  (CoupledRefS.of_coupledRef (enqueue_refines (fun _ h => h.1 : QInv N ⊆ Q) i)).seq (spin_phase N i)

/-! ### The whole thread

The phase need not be entered by a test: the swap's step itself lands where the thread is
queued (`step_test_of`), so the phase starts right after it, and what follows (idling, keeping
the predecessor, spinning) keeps the thread queued. -/

/-- CLH's acquire, as a command (`acq_code`). -/
def acqC (i : ℕ) : K St :=
  RGAlgebra.pstep (graph (markWaiting i)) ⨾ RGAlgebra.pstep (graph (enqueue i)) ⨾
    RGAlgebra.pstep (graph (keepPrev i)) ⨾ spinCmd (predFree i)

/-- CLH's release, as a command (`rel_code`). -/
def relC (i : ℕ) : K St :=
  RGAlgebra.pstep (graph (handOver i)) ⨾ RGAlgebra.pstep (graph (takePrev i))

/-- The abstract acquire: join the queue, spin until at the head. -/
def acqA (i : ℕ) : K (List ℕ) := RGAlgebra.pstep (graph (· ++ [i])) ⨾ spinCmd (atHead i)

/-- The abstract release: leave the head. -/
def relA : K (List ℕ) := RGAlgebra.pstep (graph List.tail)

/-- A CLH thread: acquire and release, forever. -/
def workerC (i : ℕ) : K St := iter (acqC i ⨾ relC i)

/-- An abstract thread (`Lock_Abstract_Queue`). -/
def workerA (i : ℕ) : K (List ℕ) := iter (acqA i ⨾ relA)

variable [∀ σ, InfiniteSync (K σ) σ] [∀ σ, Subsystems (K σ) σ]

/-- **Acquiring refines the abstract acquire**, under the coupling with the invariant, along
the rely. -/
theorem acqC_refines (N i : ℕ) {G : Set ((St × List ℕ) × (St × List ℕ))} :
    (acqC i : K St) ≤[QInv N; G, EnvI N i] acqA i := by
  have hRQ : QInv N ⊆ Q := fun _ h => h.1
  have hSQ : QSpin N i ⊆ Q := fun _ h => h.1.1
  have hfun : ∀ {R : Set (St × List ℕ)}, R ⊆ Q → ∀ c a a', (c, a) ∈ R → (c, a') ∈ R → a = a' :=
    fun hR c a a' h h' => Q_functional c a a' (hR h) (hR h')
  -- The swap's step lands where the thread is queued.
  have hsw : (π (graph (enqueue i)) : K St) = π (graph (enqueue i)) ⨾ τ (Queued i) :=
    (step_test_of fun x (hx : x.2 = enqueue i x.1) => by
      change i ∈ x.2.queue; rw [hx]; simp [enqueue]).symm
  have hC : (acqC i : K St) =
      (RGAlgebra.pstep (graph (markWaiting i)) ⨾ RGAlgebra.idle ⨾ π (graph (enqueue i))) ⨾
        (τ (Queued i) ⨾ ((RGAlgebra.idle ⨾ RGAlgebra.pstep (graph (keepPrev i))) ⨾
          spinCmd (predFree i))) := by
    have he : (RGAlgebra.pstep (graph (enqueue i)) : K St) =
        (RGAlgebra.idle ⨾ π (graph (enqueue i))) ⨾ RGAlgebra.idle := rfl
    conv_lhs => rw [acqC, he, hsw]
    simp only [SeqAlgebra.seq_assoc]
  have hA : (acqA i : K (List ℕ)) =
      (RGAlgebra.idle ⨾ RGAlgebra.idle ⨾ π (graph (· ++ [i]))) ⨾
        ((RGAlgebra.idle ⨾ RGAlgebra.idle) ⨾ spinCmd (atHead i)) := by
    rw [acqA, RGAlgebra.pstep, idle_seq_idle]
    simp only [SeqAlgebra.seq_assoc]
  rw [hC, hA]
  refine CoupledRefS.seq (CoupledRefS.of_coupledRef ?_) (CoupledRefS.phase (w := Set.diagonal St ∪
    graph (keepPrev i)) ?_ ?_ (fun _ hx _ _ h => hx.1.2.2.2.2.1.1.mp h)
    (CoupledRefS.of_coupledRef ?_))
  · -- Before the phase: marking the node idles, and the swap's step joins the queue.
    refine ((idle_of_queue hRQ (f := markWaiting i) fun _ => rfl).seq
      (CoupledRef.idle (hfun hRQ))).seq (CoupledRef.step fun c c' a a' (h : c' = _) ha ha' => ?_)
    change a' = a ++ [i]
    rw [show a = c.queue from hRQ ha, show a' = c'.queue from hRQ ha', h]
    rfl
  · -- The phase's own steps: idling, keeping the predecessor, spinning.
    have hd : Set.diagonal St ⊆ Set.diagonal St ∪ graph (keepPrev i) := Set.subset_union_left
    exact (seq_mono (seq_mono (idle_le_guar.trans (guar_mono hd))
      (pstep_le_guar (graph (keepPrev i))))
      ((spinCmd_le_guar (predFree i)).trans (guar_mono hd))).trans
      ((seq_mono_left (guar_seq_guar _) _).trans (guar_seq_guar _))
  · rintro x (hx | hx) h
    · change x.1 = x.2 at hx; rw [← hx]; exact h
    · change x.2 = keepPrev i x.1 at hx; rw [hx]; exact h
  · -- In the phase: idling, keeping the predecessor idles, and the spins match.
    exact ((CoupledRef.idle (hfun hSQ)).seq (idle_of_queue hSQ (f := keepPrev i) fun _ => rfl)).seq
      (spin_refines N i)

omit [∀ σ, InfiniteSync (K σ) σ] [∀ σ, Subsystems (K σ) σ] in
/-- Releasing refines the abstract release, under the coupling with the invariant, along the
rely. -/
theorem relC_refines (N i : ℕ) {G : Set ((St × List ℕ) × (St × List ℕ))} :
    (relC i : K St) ≤[QInv N; G, EnvI N i] relA :=
  CoupledRefS.of_coupledRef (release_refines (fun _ h => h.1 : QInv N ⊆ Q) i)

/-- **A CLH thread refines an abstract queue-lock thread**, acquiring and releasing forever,
under the coupling that the abstract queue is CLH's ghost queue and the invariant holds, with
CLH's rely as the environment. -/
theorem workerC_refines (N i : ℕ) {G : Set ((St × List ℕ) × (St × List ℕ))} :
    (workerC i : K St) ≤[QInv N; G, EnvI N i] workerA i :=
  CoupledRefS.iter ((acqC_refines N i).seq (relC_refines N i))

/-! ### The threads' guarantees, from S16

S16 proves each CLH thread's rely-guarantee triple for its program. A program's runs are
commands (`Comp.run`), and those of S16's programs include the commands above, so the triple
bounds them. -/

section Guarantee

omit [Presheaf K] [∀ σ, InfiniteSync (K σ) σ] [∀ σ, Subsystems (K σ) σ] in
/-- A partial triple bounds the program's runs from its precondition by its rely and
guarantee. -/
theorem test_seq_run_le {r g : Set (St × St)} {p : Set St} {m : Comp (K St) Unit}
    {q : Unit → Set St} (h : Comp.RGPTriple r g p m q) : (τ p ⨾ m.run : K St) ≤ rgSpec r g := by
  have h' := Comp.run_le_of_le_spec h
  rw [← Comp.cmd_bind_eq, Comp.run_cmd_bind] at h'
  exact h'.trans (iSup_le fun _ => rgp_le_rgSpec _ _ _)

omit [Presheaf K] [∀ σ, InfiniteSync (K σ) σ] [∀ σ, Subsystems (K σ) σ] in
/-- An atomic update is the padded step of its graph. -/
theorem update_eq_cmd (f : St → St) :
    (Comp.update f : Comp (K St) Unit) = Comp.cmd (RGAlgebra.pstep (graph f)) := by
  unfold Comp.update Comp.atomic
  rw [Comp.spec_unit]
  congr 2
  ext x
  simp [graph, eq_comm]

omit [Presheaf K] [∀ σ, InfiniteSync (K σ) σ] [∀ σ, Subsystems (K σ) σ] in
/-- A test's run with outcome `b` includes the stuttering step where `c` is `b`. -/
theorem check_ret_ge (c : St → Bool) (b : Bool) :
    (RGAlgebra.pstep (testRel c b) : K St) ≤ (Comp.check c : Comp (K St) Bool).ret b := by
  unfold Comp.check Comp.atomic
  rw [Comp.spec_ret]
  refine le_sup_of_le_left (le_of_eq (congrArg _ ?_))
  ext x
  simp only [testRel, Set.mem_ofPred_eq, Prod.mk.injEq]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₂, h₁.symm⟩, fun ⟨h₁, h₂⟩ => ⟨h₂.symm, h₁⟩⟩

omit [Presheaf K] [∀ σ, InfiniteSync (K σ) σ] [∀ σ, Subsystems (K σ) σ] in
/-- The spin's runs include its command. -/
theorem spin_le_run (c : St → Bool) :
    (spinCmd c : K St) ≤ (Comp.spinUntil c : Comp (K St) Unit).run := by
  unfold Comp.spinUntil Comp.loopUntil
  rw [Comp.run_bind_pure, Comp.run_forIn_unit, Comp.run_unit, Comp.run_unit]
  refine seq_mono (iter_mono ?_) ?_
  · rw [Comp.bind_ret]
    refine le_sup_of_le_right (le_iSup_of_le (ForInStep.yield ()) ?_)
    rw [Comp.bind_ret]
    refine le_trans ?_ (seq_mono_left (le_sup_of_le_right (le_iSup_of_le false le_rfl)) _)
    simp only [Bool.false_eq_true, ↓reduceIte, Comp.bind_ret, Comp.pure_ret, Comp.pure_div,
      Comp.unit_self, bot_sup_eq]
    rw [Comp.yields_yield, Comp.pure_ret, Comp.unit_self]
    simp only [SeqAlgebra.seq_nil, iSup_const]
    exact check_ret_ge c false
  · rw [Comp.bind_ret]
    refine le_sup_of_le_right (le_iSup_of_le (ForInStep.done ()) ?_)
    rw [Comp.bind_ret]
    refine le_trans ?_ (seq_mono_left (le_sup_of_le_right (le_iSup_of_le true le_rfl)) _)
    simp only [↓reduceIte, Comp.pure_ret, Comp.unit_self, Comp.dones_done, SeqAlgebra.seq_nil]
    exact check_ret_ge c true

omit [∀ σ, Tests (K σ) (Set σ)] [∀ σ, SyncSteps (K σ) σ] [Presheaf K] [∀ σ, InfiniteSync (K σ) σ]
  [∀ σ, Subsystems (K σ) σ] in
/-- A bind's runs include a run of the first, then of the rest. -/
theorem run_seq_le_run_bind (m : Comp (K St) Unit) (k : Unit → Comp (K St) Unit) :
    (m.run ⨾ (k ()).run : K St) ≤ (m >>= k).run := by
  rw [Comp.run_bind, Comp.toProg_apply, Comp.run_unit]
  exact le_sup_of_le_right (le_iSup_of_le () le_rfl)

omit [Presheaf K] [∀ σ, InfiniteSync (K σ) σ] [∀ σ, Subsystems (K σ) σ] in
theorem acqC_le_run (i : ℕ) : (acqC i : K St) ≤ (acquire i : Comp (K St) Unit).run := by
  unfold acquire acqC
  rw [update_eq_cmd, Comp.run_cmd_bind, update_eq_cmd, Comp.run_cmd_bind, update_eq_cmd,
    Comp.run_cmd_bind]
  simp only [SeqAlgebra.seq_assoc]
  exact seq_mono_right _ (seq_mono_right _ (seq_mono_right _ (spin_le_run _)))

omit [Presheaf K] [∀ σ, InfiniteSync (K σ) σ] [∀ σ, Subsystems (K σ) σ] in
theorem relC_le_run (i : ℕ) : (relC i : K St) ≤ (release i : Comp (K St) Unit).run := by
  unfold release relC
  rw [update_eq_cmd, Comp.run_cmd_bind, update_eq_cmd, Comp.cmd_run]

/-- A CLH thread as it runs: iterations of acquiring and releasing, and, since it never exits,
one that never ends. -/
def workerC' (i : ℕ) : K St := iter (acqC i ⨾ relC i) ⨾ ((acqC i ⨾ relC i) ⨾ ⊥)

/-- An abstract thread as it runs. -/
def workerA' (i : ℕ) : K (List ℕ) := iter (acqA i ⨾ relA) ⨾ ((acqA i ⨾ relA) ⨾ ⊥)

omit [Presheaf K] [∀ σ, InfiniteSync (K σ) σ] [∀ σ, Subsystems (K σ) σ] in
theorem workerC'_le_run (i : ℕ) : (workerC' i : K St) ≤ (worker i : Comp (K St) Unit).run := by
  unfold worker workerC'
  rw [Comp.run_bind_pure, Comp.run_forIn_unit, Comp.run_unit, Comp.run_unit]
  refine seq_mono (iter_mono ?_) ?_
  · rw [Comp.bind_ret]
    refine le_sup_of_le_right (le_iSup_of_le (ForInStep.yield ()) ?_)
    rw [Comp.yields_yield, Comp.pure_ret, Comp.unit_self, SeqAlgebra.seq_nil, Comp.bind_ret]
    refine le_sup_of_le_right (le_iSup_of_le () ?_)
    rw [Comp.bind_ret]
    refine seq_mono ((acqC_le_run i).trans_eq (Comp.run_unit _))
      (le_sup_of_le_right (le_iSup_of_le () ?_))
    rw [Comp.pure_ret, Comp.unit_self, SeqAlgebra.seq_nil]
    exact (relC_le_run i).trans_eq (Comp.run_unit _)
  · rw [Comp.bind_ret]
    refine le_sup_of_le_left ?_
    rw [Comp.bind_div]
    refine le_sup_of_le_right (le_iSup_of_le () ?_)
    rw [Comp.bind_div, SeqAlgebra.seq_assoc]
    refine seq_mono ((acqC_le_run i).trans_eq (Comp.run_unit _))
      (le_sup_of_le_right (le_iSup_of_le () ?_))
    rw [Comp.pure_div]
    exact seq_mono_left ((relC_le_run i).trans_eq (Comp.run_unit _)) _

end Guarantee


/-! ### All the threads

Each thread, from where it starts, keeps to its guarantee while its environment keeps to its rely
(S16, through `workerC'_le_run`), and refines an abstract thread along its rely. The rely-guarantee
rule for coupled refinement (`RGAlgebra.CoupledRefS.par_rg`) composes them, thread by thread. -/

omit [Presheaf K] [∀ σ, InfiniteSync (K σ) σ] [∀ σ, Subsystems (K σ) σ] in
/-- A CLH thread from where it starts keeps to its guarantee while its environment keeps to its
rely (S16's `worker_rg`). -/
theorem thread_guar (N i : ℕ) (hi : i < N) :
    (τ (Mid0 i ∩ Invar N) ⨾ workerC' i : K St) ≤ rgSpec (relRTC (Rely N i)) (Guar N i) :=
  (seq_mono_right _ (workerC'_le_run i)).trans (test_seq_run_le (worker_rg (C := K St) N i hi))

/-- A CLH thread as it runs refines an abstract thread as it runs, along the rely. -/
theorem workerC'_refines (N i : ℕ) {G : Set ((St × List ℕ) × (St × List ℕ))} :
    (workerC' i : K St) ≤[QInv N; G, EnvI N i] workerA' i :=
  have hA := (acqC_refines N i (G := G)).seq (relC_refines N i (G := G))
  (CoupledRefS.iter hA).seq (hA.seq CoupledRefS.bot)

/-- What threads `n, …, N - 1` may do. -/
def Envs (N n : ℕ) : Set (St × St) := Set.diagonal St ∪ {x | ∃ k, n ≤ k ∧ k < N ∧ x ∈ Guar N k}

/-- What threads `0, …, n - 1` rely on. -/
def Relies (N n : ℕ) : Set (St × St) := {x | ∀ k < n, x ∈ relRTC (Rely N k)}

/-- What threads `0, …, n - 1` guarantee. -/
def Guars (N n : ℕ) : Set (St × St) := {x | ∃ k < n, x ∈ Guar N k}

/-- CLH threads `0, …, n - 1` in parallel, each from where it starts. -/
def sysC (N : ℕ) : ℕ → K St
  | 0 => RelyGuaranteeAlgebra.skip
  | n + 1 => (τ (Mid0 n ∩ Invar N) ⨾ workerC' n) ∥ sysC N n

/-- Abstract threads `0, …, n - 1` in parallel. -/
def sysA : ℕ → K (List ℕ)
  | 0 => RelyGuaranteeAlgebra.skip
  | n + 1 => workerA' n ∥ sysA n

theorem guar_le_relRTC {N j k : ℕ} (hk : k < N) (hjk : j ≠ k) : Guar N j ⊆ relRTC (Rely N k) :=
  (guar_le_rely N hk hjk).trans (subset_relRTC _)

theorem diagonal_le_relRTC (N k : ℕ) : Set.diagonal St ⊆ relRTC (Rely N k) :=
  (diagonal_le_rely N k).trans (subset_relRTC _)

omit [Presheaf K] [∀ σ, InfiniteSync (K σ) σ] [∀ σ, Subsystems (K σ) σ] in
/-- Threads `0, …, n - 1` keep to their guarantees while their environment keeps to all their
relies. -/
theorem sysC_guar (N : ℕ) : ∀ n ≤ N, (sysC N n : K St) ≤ rgSpec (Relies N n) (Guars N n)
  | 0, _ => skip_le_rgSpec _ _
  | n + 1, hn => by
    have hnN : n < N := hn
    refine (par_mono (thread_guar N n hnN) (sysC_guar N n (Nat.le_of_lt hnN))).trans
      (rgSpec_par (fun x hx => hx n (Nat.lt_succ_self n))
        (fun x hx k hk => hx k (Nat.lt_succ_of_lt hk))
        (fun x hx k hk => guar_le_relRTC (k := k) (by omega) (Nat.ne_of_gt hk) hx)
        (fun x ⟨k, hk, hx⟩ => guar_le_relRTC hnN (Nat.ne_of_lt hk) hx)
        (fun x hx => ⟨n, Nat.lt_succ_self n, hx⟩)
        (fun x ⟨k, hk, hx⟩ => ⟨k, Nat.lt_succ_of_lt hk, hx⟩))

variable (D : Type*) [TwoThreadAlgebra D (St × List ℕ)] [ParSpan (K (St × List ℕ)) (St × List ℕ) D]
  [ParSpanLaws (K (St × List ℕ)) (St × List ℕ) D] [TwoThreadSync D (St × List ℕ)]

include D in
/-- **Threads `0, …, n - 1` of CLH refine abstract queue-lock threads**, with threads
`n, …, N - 1` as their environment. -/
theorem sys_refines (N : ℕ) : ∀ n ≤ N,
    (sysC N n : K St) ≤[QInv N; Set.univ, relPre Prod.fst (Envs N n)] (sysA n : K (List ℕ))
  | 0, _ => CoupledRefS.of_coupledRef CoupledRef.skip
  | n + 1, hn => by
    have hnN : n < N := hn
    refine CoupledRefS.par_rg (D := D) (thread_guar N n hnN) (sysC_guar N n (Nat.le_of_lt hnN))
      ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun x ⟨_, hx⟩ k hk => guar_le_relRTC (k := k) (by omega) (Nat.ne_of_gt hk) hx
    · exact fun x ⟨_, k, hk, hx⟩ => guar_le_relRTC hnN (Nat.ne_of_lt hk) hx
    · rintro x (hx | ⟨k, hk, hkN, hx⟩)
      · exact diagonal_le_relRTC N n hx
      · exact guar_le_relRTC hnN (by omega) hx
    · rintro x (hx | ⟨k, hk, hkN, hx⟩) j hj
      · exact diagonal_le_relRTC N j hx
      · exact guar_le_relRTC (by omega) (by omega) hx
    · refine ((workerC'_refines N n).mono (test_seq_le _ _) le_rfl).mono_sim subset_rfl ?_
      rintro x ((hx | ⟨k, hk, hkN, hx⟩) | ⟨_, k, hk, hx⟩)
      · exact diagonal_le_rely N n hx
      · exact guar_le_rely N hnN (by omega) hx
      · exact guar_le_rely N hnN (by omega) hx
    · refine (sys_refines N n (Nat.le_of_lt hnN)).mono_sim (Set.subset_univ _) ?_
      rintro x ((hx | ⟨k, hk, hkN, hx⟩) | ⟨_, hx⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨k, by omega, hkN, hx⟩
      · exact Or.inr ⟨n, le_rfl, hnN, hx⟩

include D in
/-- **The CLH lock refines the abstract queue lock**: `N` CLH threads, each acquiring and
releasing forever from where it starts, refine `N` abstract queue-lock threads, under the coupling
that the abstract queue is CLH's ghost queue and the invariant holds, with nothing else running. -/
theorem clh_refines (N : ℕ) :
    (sysC N N : K St) ≤[QInv N; Set.univ, relPre Prod.fst (Set.diagonal St)]
      (sysA N : K (List ℕ)) :=
  (sys_refines D N N le_rfl).mono_sim subset_rfl fun _ hx => Or.inl hx

/-! ### The closed system

What can be observed of CLH, run from its start with nothing else running, through its ghost
queue, is something the abstract queue lock can do: every sequence of queues the `N` CLH threads
go through is one `N` abstract threads go through. The coupling is kept: from the start it holds
(S16's `init_pre`), and every step the threads take keeps the invariant (their guarantees). -/

instance : Nonempty St := ⟨⟨fun _ => ⟨false⟩, 0, id, id, id, [], 0, id⟩⟩

/-- What is observed of CLH: its ghost queue. -/
def queueLens : Optics.LawfulLens St (List ℕ) where
  get s := s.queue
  set s q := { s with queue := q }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

theorem cplObs_QInv (N : ℕ) : cplObs queueLens (wholeLens (List ℕ)) (QInv N) = QInv N :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, h.1.symm⟩⟩

include D in
/-- **The CLH lock implements the abstract queue lock**: run from its start, with nothing else
running, every sequence of ghost queues of `N` CLH threads, each acquiring and releasing forever,
is a sequence of queues of `N` abstract queue-lock threads. -/
theorem clh_implements (N : ℕ) (hN : 0 < N) :
    ImplementsE queueLens (Set.diagonal St) (Init N) (sysC N N : K St)
      (wholeLens (List ℕ)) (Set.diagonal (List ℕ)) Set.univ (sysA N : K (List ℕ)) := by
  refine ImplementsE.of_coupledRefS_rg queueLens (wholeLens _) (QInv N) Set.univ ?_ ?_
    (sysC_guar N N le_rfl) (fun x hx k _ => diagonal_le_relRTC N k hx) ?_ ?_
  · intro c a c' hca hq hc
    obtain rfl : c = c' := hc
    exact ⟨a, Set.mem_diagonal a, hca, hq⟩
  · exact fun c hc => ⟨c.queue, trivial, ⟨rfl, (init_pre N c hc 0 hN).2⟩, rfl⟩
  · rintro c a c' ⟨-, hc⟩ - ⟨k, -, hg | ⟨-, hc', -⟩⟩
    · obtain rfl : c' = c := hg
      exact ⟨c'.queue, ⟨rfl, hc⟩, rfl, trivial⟩
    · exact ⟨c'.queue, ⟨rfl, hc'⟩, rfl, trivial⟩
  · rw [cplObs_QInv]
    exact (clh_refines D N).mono_sim subset_rfl fun _ hx => hx.1

end Showcase.CLHRefines

/-! ### Over runs

The theorems above hold in any model with the laws they use. Runs, the library's semantics, are
one (`Obs`): every law is an instance there, the synchronisation of two threads among them
(`Obs.Cmd.instTwoThreadSync`). So the CLH lock implements the abstract queue lock over runs. -/

namespace Showcase.CLHRefines

open RGAlgebra Showcase.CLH

/-- Commands over runs of states `σ`. -/
abbrev Run (σ : Type) := Obs.Cmd (Obs.Flagged.fails (Obs.Runs σ Obs.Agent))

/-- **Over runs, the CLH lock implements the abstract queue lock**: run from its start with
nothing else running, every sequence of ghost queues of `N` CLH threads is one of `N` abstract
queue-lock threads. -/
theorem clh_implements_runs (N : ℕ) (hN : 0 < N) :
    ImplementsE queueLens (Set.diagonal St) (Init N) (sysC N N : Run St)
      (wholeLens (List ℕ)) (Set.diagonal (List ℕ)) Set.univ (sysA N : Run (List ℕ)) :=
  clh_implements (Obs.Cmd (Obs.Flagged.fails (Obs.Runs (St × List ℕ) Obs.Agent2))) N hN

end Showcase.CLHRefines
