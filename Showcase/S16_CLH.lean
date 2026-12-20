import RGAlgebra
import Showcase.Queue

/-!
# 16. The CLH lock, ported from the AFP

The CLH queue lock as verified in Isabelle in the AFP entry *Rely-Guarantee Verification of the
CLH and MCS Locks* (Colvin, Heiner, Höfner, Su, 2026; theory `CLH`, with the queue contract of
`RG_Locks.Concurrent_Queue_Contract`, BSD 2-Clause), ported definition by definition and lemma
by lemma, under the same rely-guarantee reading: partial correctness, relies and guarantees on
pairs of states, the rely lifted to keep an invariant and the guarantee restricted to it.

A thread enqueues by swapping its own node in as the tail, keeping the old tail as its
predecessor, and spins until the predecessor's node is free; it releases by freeing its own node
and taking the predecessor's as its own for next time. Ghost state records the queue of threads
and which node each owns: the invariant is that the queue's nodes chain through the predecessor
pointers from a spare node, free, to the tail, every queued thread's node waiting. Each thread's
rely is the *contract* the others keep with it (`Contract`): its own pointers and its node's flag
are its own, and the queue changes only as it allows (others join at the back, and those before
it leave from the front). Each thread guarantees every other thread's contract (`Guar`).

* `acquire_rg`: from not queued, a thread ends at the head of the queue (`acq_combined`).
* `release_rg`: from the head, it ends not queued, owning its predecessor's node
  (`rel_combined`).
* `worker_rg`: acquiring and releasing forever (`clhs_local_loop`).
* `clh`: `N` threads doing so in parallel from the start keep to their guarantees
  (`clhs__global`).

As in the original, each atomic step is proved from the assertion before it to the one after it,
each kept by the rely, with rg-algebra's rules for programs of atomic steps
(`RGAlgebra.AtomicRG`): `Comp.FTripleS.update` (Isabelle's `rg_basic_inv`),
`Comp.RGPTriple.spinUntil` (`rg_spinloop`) and `Comp.RGPTriple.parN`
(`rg_multi_parallel_subgoals`). Their triples are under the reflexive and transitive closure of
the rely, which allows the same environment.

Differences from the Isabelle: pointers are addresses, since CLH never uses a null one; the
number of threads is a parameter `N` rather than a constant; the guard of the spin loop is read
in one atomic step, as a `while` guard is evaluated in `HOL-Hoare_Parallel`.
-/

namespace Showcase.CLH

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Showcase.Queue

/-! ### The state (`CLH.clhs_state`) -/

/-- A node of the queue: whether its owner still holds or waits for the lock. -/
structure Node where
  wait : Bool

/-- The lock's state: a heap of nodes, the tail pointer, each thread's pointers, and the ghost
queue with the ghost ownership of nodes (`aux_queue`, `aux_lone`, `aux_reserved`). Pointers are
addresses; CLH never uses a null one. -/
structure St where
  heap : ℕ → Node
  tail : ℕ
  prev : ℕ → ℕ
  myptr : ℕ → ℕ
  tmp : ℕ → ℕ
  queue : List ℕ
  lone : ℕ
  reserved : ℕ → ℕ

variable (N : ℕ)

/-- The start: an empty queue, and the tail at the spare node `N`, which does not wait. -/
def Init : Set St :=
  {s | s.queue = [] ∧ s.tail = s.lone ∧ s.tail = N ∧ (s.heap s.tail).wait = false ∧
    ∀ i < N, s.myptr i = i ∧ s.reserved i = i}

/-- The invariant (`clhs_invar`): the queue's nodes chain through `prev` from the spare node to
the tail, the spare node does not wait and every queued thread's node does, the queue is a list of
distinct threads, and threads own distinct nodes, none of them the spare one. -/
def Invar : Set St :=
  {s | s.lone :: s.queue.map s.reserved = s.queue.map s.prev ++ [s.tail] ∧
    (s.heap s.lone).wait = false ∧ (∀ i ∈ s.queue, (s.heap (s.reserved i)).wait = true) ∧
    s.queue.Nodup ∧ (∀ i ∈ s.queue, i < N) ∧
    (∀ i < N, ∀ j < N, s.reserved i = s.reserved j → i = j) ∧ ∀ i < N, s.reserved i ≠ s.lone}

/-- What the others promise thread `i` (`clhs_contract`): its pointers are its own, the queue
changes only as `i` allows, and its node's flag is its own. -/
def Contract (i : ℕ) : Set (St × St) :=
  {p | p.2.myptr i = p.1.myptr i ∧ p.2.prev i = p.1.prev i ∧ p.2.tmp i = p.1.tmp i ∧
    p.2.reserved i = p.1.reserved i ∧ QueueContract i p.1.queue p.2.queue ∧
    (p.2.heap (p.2.reserved i)).wait = (p.1.heap (p.1.reserved i)).wait}

/-- Thread `i`'s rely: the contract, keeping the invariant (`lift_rely`). -/
def Rely (i : ℕ) : Set (St × St) := {p | p ∈ Contract i ∧ (p.1 ∈ Invar N → p.2 ∈ Invar N)}

/-- Thread `i`'s guarantee: stuttering, or between states of the invariant what every other
thread is promised (`lift_guar` of `for_others`). -/
def Guar (i : ℕ) : Set (St × St) :=
  {p | p.2 = p.1 ∨ p.1 ∈ Invar N ∧ p.2 ∈ Invar N ∧ ∀ j < N, j ≠ i → p ∈ Contract j}

theorem diagonal_le_guar (i : ℕ) : Set.diagonal St ⊆ Guar N i := fun _ h => Or.inl h.symm

/-! ### The program (`acq_code`, `rel_code`) -/

section Program

/-- Mark the own node waiting. -/
def markWaiting (i : ℕ) (s : St) : St :=
  { s with heap := Function.update s.heap (s.myptr i) ⟨true⟩ }

/-- Swap the own node in as the tail, remembering the old tail as the predecessor; the ghost queue
gains `i`. -/
def enqueue (i : ℕ) (s : St) : St :=
  { s with prev := Function.update s.prev i s.tail, tail := s.myptr i, queue := s.queue ++ [i] }

/-- Keep the predecessor. -/
def keepPrev (i : ℕ) (s : St) : St := { s with tmp := Function.update s.tmp i (s.prev i) }

/-- Clear the own node's flag; the ghost queue loses its head, and the ghost spare node and `i`'s
node swap (`set_flag`, `exchange`). -/
def handOver (i : ℕ) (s : St) : St :=
  { s with heap := Function.update s.heap (s.myptr i) ⟨false⟩, lone := s.reserved i,
           reserved := Function.update s.reserved i s.lone, queue := s.queue.tail }

/-- Take the predecessor's node as the own. -/
def takePrev (i : ℕ) (s : St) : St := { s with myptr := Function.update s.myptr i (s.tmp i) }

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set St)] [SyncSteps C St]

/-- Acquire: mark the own node waiting, enqueue it, keep the predecessor, spin while it waits. -/
noncomputable def acquire (i : ℕ) : Comp C Unit := do
  Comp.update (markWaiting i)
  Comp.update (enqueue i)
  Comp.update (keepPrev i)
  Comp.spinUntil fun s => !(s.heap (s.prev i)).wait

/-- Release: hand the lock over, and take the predecessor's node. -/
noncomputable def release (i : ℕ) : Comp C Unit := do
  Comp.update (handOver i)
  Comp.update (takePrev i)

/-- A thread: acquire and release, forever. -/
noncomputable def worker (i : ℕ) : Comp C Unit := do
  repeat
    acquire i
    release i

end Program

/-! ### The rule for a step (`method_basic_inv`)

Isabelle's rule for an atomic step (`Comp.FTripleS.update`), the guarantee being every other
thread's contract, between states of the invariant. -/

section Rules

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set St)] [SyncSteps C St]
variable {N} {i : ℕ}

theorem step_rg {P Q : Set St} {f : St → St} (hP : Stable (P ∩ Invar N) (Rely N i))
    (hQ : Stable (Q ∩ Invar N) (Rely N i)) (hinv : ∀ s ∈ P ∩ Invar N, f s ∈ Invar N)
    (hpost : ∀ s ∈ P ∩ Invar N, f s ∈ Q)
    (hguar : ∀ s ∈ P ∩ Invar N, ∀ j < N, j ≠ i → (s, f s) ∈ Contract j) :
    Comp.FTripleS rgpFamily false (relRTC (Rely N i)) (Guar N i) (P ∩ Invar N)
      (Comp.update f : Comp C Unit) (fun _ => true) fun _ => Q ∩ Invar N :=
  Comp.FTripleS.update (diagonal_le_guar N i) hP hQ hinv hpost fun s hs =>
    Or.inr ⟨hs.2, hinv s hs, hguar s hs⟩

end Rules

/-! ### Lemmas on the invariant -/

/-- The head's predecessor is the spare node (`prev_hd_is_lone`). -/
theorem prev_head {s : St} (hs : s.lone :: s.queue.map s.reserved = s.queue.map s.prev ++ [s.tail])
    {i : ℕ} {t : List ℕ} (hq : s.queue = i :: t) : s.prev i = s.lone := by
  rw [hq] at hs
  exact (List.cons.inj hs).1.symm

/-- A queued thread whose predecessor does not wait is at the head (`in_queue_not_wait_is_head`):
every queued thread's predecessor but the head's is some queued thread's node, which waits. -/
theorem atHead_of_not_wait {s : St} (hs : s ∈ Invar N) {i : ℕ} (hi : i ∈ s.queue)
    (hw : (s.heap (s.prev i)).wait = false) : AtHead i s.queue := by
  obtain ⟨hc, -, hwait, -⟩ := hs
  rcases hq : s.queue with _ | ⟨a, t⟩
  · simp [hq] at hi
  by_cases ha : a = i
  · exact atHead_iff.mpr ⟨t, by rw [ha]⟩
  have hit : i ∈ t := by simpa [hq, Ne.symm ha] using hi
  rw [hq, List.map_cons, List.map_cons, List.cons_append] at hc
  have hm : s.prev i ∈ (a :: t).map s.reserved := by
    rw [List.map_cons, (List.cons.inj hc).2]
    exact List.mem_append_left _ (List.mem_map_of_mem hit)
  obtain ⟨k, hk, hke⟩ := List.mem_map.mp hm
  have := hwait k (hq ▸ hk)
  rw [hke, hw] at this
  exact absurd this (by decide)

/-! ### The steps

Each step as in the AFP theory: the assertion before it and after it, each kept by the rely
(`stable_clhs`), and the step keeping the invariant and every other thread's contract. -/

/-- Before acquiring, and after releasing (`acq_mid_0`). -/
def Mid0 (i : ℕ) : Set St := {s | i ∉ s.queue ∧ s.myptr i = s.reserved i}

/-- The own node marked waiting (`acq_mid_1`). -/
def Mid1 (i : ℕ) : Set St :=
  {s | i ∉ s.queue ∧ s.myptr i = s.reserved i ∧ (s.heap (s.myptr i)).wait = true}

/-- Queued (`acq_mid_2`). -/
def Mid2 (i : ℕ) : Set St := {s | i ∈ s.queue ∧ s.myptr i = s.reserved i}

/-- Queued, the predecessor kept (`acq_mid_3`). -/
def Mid3 (i : ℕ) : Set St := {s | i ∈ s.queue ∧ s.myptr i = s.reserved i ∧ s.tmp i = s.prev i}

/-- Holding the lock (`acq_mid_4`). -/
def Mid4 (i : ℕ) : Set St := {s | AtHead i s.queue ∧ s.myptr i = s.reserved i ∧ s.tmp i = s.lone}

/-- Handed over, the predecessor's node now the own (`rel_mid_1`). -/
def RelMid (i : ℕ) : Set St := {s | i ∉ s.queue ∧ s.tmp i = s.reserved i}

section Steps

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set St)] [SyncSteps C St]
variable {N} {i : ℕ}

theorem stable_mid0 : Stable (Mid0 i ∩ Invar N) (Rely N i) :=
  fun _ ⟨⟨hm, _, _, hr, hq, _⟩, hI⟩ ⟨⟨hn, he⟩, hx⟩ =>
    ⟨⟨fun h => hn (hq.1.mpr h), by rw [hm, hr, he]⟩, hI hx⟩

theorem stable_mid1 : Stable (Mid1 i ∩ Invar N) (Rely N i) :=
  fun _ ⟨⟨hm, _, _, hr, hq, hw⟩, hI⟩ ⟨⟨hn, he, hwt⟩, hx⟩ =>
    ⟨⟨fun h => hn (hq.1.mpr h), by rw [hm, hr, he], by rw [hm, he, ← hr, hw, ← he, hwt]⟩, hI hx⟩

theorem stable_mid2 : Stable (Mid2 i ∩ Invar N) (Rely N i) :=
  fun _ ⟨⟨hm, _, _, hr, hq, _⟩, hI⟩ ⟨⟨hn, he⟩, hx⟩ =>
    ⟨⟨hq.1.mp hn, by rw [hm, hr, he]⟩, hI hx⟩

theorem stable_mid3 : Stable (Mid3 i ∩ Invar N) (Rely N i) :=
  fun _ ⟨⟨hm, hp, ht, hr, hq, _⟩, hI⟩ ⟨⟨hn, he, htp⟩, hx⟩ =>
    ⟨⟨hq.1.mp hn, by rw [hm, hr, he], by rw [ht, hp, htp]⟩, hI hx⟩

/-- The spare node does not move while `i` holds the lock: it is the head's predecessor. -/
theorem stable_mid4 : Stable (Mid4 i ∩ Invar N) (Rely N i) := by
  rintro ⟨x, y⟩ ⟨⟨hm, hp, ht, hr, hq, -⟩, hI⟩ ⟨⟨hh, he, htl⟩, hx⟩
  have hy := hI hx
  have hh' := hq.atHead hh
  obtain ⟨t, hxt⟩ := atHead_iff.mp hh
  obtain ⟨t', hyt⟩ := atHead_iff.mp hh'
  refine ⟨⟨hh', by simp only at hm hr ⊢; rw [hm, hr, he], ?_⟩, hy⟩
  simp only at hp ht ⊢
  rw [ht, htl, ← prev_head hx.1 hxt, ← hp, prev_head hy.1 hyt]

theorem stable_relMid : Stable (RelMid i ∩ Invar N) (Rely N i) :=
  fun _ ⟨⟨_, _, ht, hr, hq, _⟩, hI⟩ ⟨⟨hn, he⟩, hx⟩ =>
    ⟨⟨fun h => hn (hq.1.mpr h), by rw [ht, hr, he]⟩, hI hx⟩

/-- Marking the own node waiting (`acq_1`): no queued node is the own one. -/
theorem acq1 (hi : i < N) :
    Comp.FTripleS rgpFamily false (relRTC (Rely N i)) (Guar N i) (Mid0 i ∩ Invar N)
      (Comp.update (markWaiting i) : Comp C Unit) (fun _ => true) fun _ => Mid1 i ∩ Invar N := by
  refine step_rg stable_mid0 stable_mid1 ?_ ?_ ?_
  · rintro s ⟨⟨hn, he⟩, hc, hl, hw, hnd, hlt, hinj, hne⟩
    refine ⟨hc, ?_, fun j hj => ?_, hnd, hlt, hinj, hne⟩
    · change (Function.update s.heap (s.myptr i) ⟨true⟩ s.lone).wait = false
      rw [Function.update_of_ne (by rw [he]; exact (hne i hi).symm)]
      exact hl
    · change (Function.update s.heap (s.myptr i) ⟨true⟩ (s.reserved j)).wait = true
      rw [Function.update_apply]
      split_ifs
      · rfl
      · exact hw j hj
  · rintro s ⟨⟨hn, he⟩, -⟩
    exact ⟨hn, he, by simp [markWaiting]⟩
  · rintro s ⟨⟨hn, he⟩, hc, hl, hw, hnd, hlt, hinj, hne⟩ j hj hji
    refine ⟨rfl, rfl, rfl, rfl, QueueContract.refl _ _, ?_⟩
    change (Function.update s.heap (s.myptr i) ⟨true⟩ (s.reserved j)).wait =
      (s.heap (s.reserved j)).wait
    rw [Function.update_of_ne (by rw [he]; exact fun h => hji (hinj j hj i hi h))]

/-- Enqueueing (`acq_2`): the chain of predecessors grows by the own node. -/
theorem acq2 (hi : i < N) :
    Comp.FTripleS rgpFamily false (relRTC (Rely N i)) (Guar N i) (Mid1 i ∩ Invar N)
      (Comp.update (enqueue i) : Comp C Unit) (fun _ => true) fun _ => Mid2 i ∩ Invar N := by
  refine step_rg stable_mid1 stable_mid2 ?_ ?_ ?_
  · rintro s ⟨⟨hn, he, hwt⟩, hc, hl, hw, hnd, hlt, hinj, hne⟩
    have hmap : s.queue.map (Function.update s.prev i s.tail) = s.queue.map s.prev :=
      List.map_congr_left fun j hj => Function.update_of_ne (by rintro rfl; exact hn hj) _ _
    refine ⟨?_, hl, ?_, ?_, ?_, hinj, hne⟩
    · change s.lone :: (s.queue ++ [i]).map s.reserved =
        (s.queue ++ [i]).map (Function.update s.prev i s.tail) ++ [s.myptr i]
      rw [List.map_append, List.map_append, hmap, ← List.cons_append, hc, he]
      simp
    · change ∀ j ∈ s.queue ++ [i], (s.heap (s.reserved j)).wait = true
      intro j hj
      rcases List.mem_append.mp hj with hj | hj
      · exact hw j hj
      · rw [List.mem_singleton.mp hj, ← he, hwt]
    · change (s.queue ++ [i]).Nodup
      rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton _,
        by simpa using fun (a : ℕ) (ha : a ∈ s.queue) (e : a = i) => hn (e ▸ ha)⟩
    · change ∀ j ∈ s.queue ++ [i], j < N
      intro j hj
      rcases List.mem_append.mp hj with hj | hj
      · exact hlt j hj
      · rw [List.mem_singleton.mp hj]
        exact hi
  · rintro s ⟨⟨hn, he, -⟩, -⟩
    exact ⟨List.mem_append_right _ (List.mem_singleton_self _), he⟩
  · rintro s ⟨⟨hn, he, hwt⟩, -⟩ j hj hji
    exact ⟨rfl, Function.update_of_ne hji _ _, rfl, rfl, QueueContract.enq hji, rfl⟩

/-- Keeping the predecessor (`acq_3`). -/
theorem acq3 :
    Comp.FTripleS rgpFamily false (relRTC (Rely N i)) (Guar N i) (Mid2 i ∩ Invar N)
      (Comp.update (keepPrev i) : Comp C Unit) (fun _ => true) fun _ => Mid3 i ∩ Invar N :=
  step_rg stable_mid2 stable_mid3 (fun _ h => h.2)
    (fun _ ⟨⟨hq, he⟩, _⟩ => ⟨hq, he, Function.update_self _ _ _⟩)
    fun _ _ _ _ hji => ⟨rfl, rfl, Function.update_of_ne hji _ _, rfl, QueueContract.refl _ _, rfl⟩

/-- Spinning until the predecessor's node is free (`acq_4`): then `i` is at the head, and its
predecessor is the spare node. -/
theorem acq4 :
    Comp.RGPTriple (relRTC (Rely N i)) (Guar N i) (Mid3 i ∩ Invar N)
      (Comp.spinUntil (fun s => !(s.heap (s.prev i)).wait) : Comp C Unit) fun _ => Mid4 i ∩ Invar N := by
  refine Comp.RGPTriple.spinUntil (diagonal_le_guar N i) stable_mid3 stable_mid4 fun s ⟨⟨hq, he, ht⟩, hI⟩ hfree => ?_
  have hw : (s.heap (s.prev i)).wait = false := by simpa using hfree
  have hh := atHead_of_not_wait _ hI hq hw
  obtain ⟨t, hqt⟩ := atHead_iff.mp hh
  exact ⟨hh, he, by rw [ht, prev_head hI.1 hqt]⟩

/-- Handing over (`rel_1`): the own node is freed and becomes the spare one, the spare one,
the predecessor's, becomes the own, and `i` leaves the head of the queue. -/
theorem rel1 (hi : i < N) :
    Comp.FTripleS rgpFamily false (relRTC (Rely N i)) (Guar N i) (Mid4 i ∩ Invar N)
      (Comp.update (handOver i) : Comp C Unit) (fun _ => true) fun _ => RelMid i ∩ Invar N := by
  refine step_rg stable_mid4 stable_relMid ?_ ?_ ?_
  · rintro s ⟨⟨hh, he, ht⟩, hc, hl, hw, hnd, hlt, hinj, hne⟩
    obtain ⟨t, hq⟩ := atHead_iff.mp hh
    rw [hq] at hc hw hnd hlt
    have hit : i ∉ t := (List.nodup_cons.mp hnd).1
    have hres : t.map (Function.update s.reserved i s.lone) = t.map s.reserved :=
      List.map_congr_left fun j hj => Function.update_of_ne (by rintro rfl; exact hit hj) _ _
    have hother : ∀ j ∈ t, s.reserved j ≠ s.myptr i := fun j hj e => by
      rw [hinj j (hlt j (List.mem_cons_of_mem _ hj)) i hi (e.trans he)] at hj
      exact hit hj
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change s.reserved i :: (s.queue.tail).map (Function.update s.reserved i s.lone) =
        (s.queue.tail).map s.prev ++ [s.tail]
      rw [hq, List.tail_cons, hres]
      simpa using (List.cons.inj hc).2
    · change (Function.update s.heap (s.myptr i) ⟨false⟩ (s.reserved i)).wait = false
      rw [← he, Function.update_self]
    · change ∀ j ∈ s.queue.tail, (Function.update s.heap (s.myptr i) ⟨false⟩
        (Function.update s.reserved i s.lone j)).wait = true
      rw [hq, List.tail_cons]
      intro j hj
      rw [Function.update_of_ne (f := s.reserved) (show j ≠ i by rintro rfl; exact hit hj),
        Function.update_of_ne (hother j hj)]
      exact hw j (List.mem_cons_of_mem _ hj)
    · change (s.queue.tail).Nodup
      rw [hq]
      exact (List.nodup_cons.mp hnd).2
    · change ∀ j ∈ s.queue.tail, j < N
      rw [hq]
      exact fun j hj => hlt j (List.mem_cons_of_mem _ hj)
    · intro a ha b hb hab
      change Function.update s.reserved i s.lone a = Function.update s.reserved i s.lone b at hab
      simp only [Function.update_apply] at hab
      split_ifs at hab with h₁ h₂ h₂
      · rw [h₁, h₂]
      · exact absurd hab.symm (hne b hb)
      · exact absurd hab (hne a ha)
      · exact hinj a ha b hb hab
    · intro k hk
      change Function.update s.reserved i s.lone k ≠ s.reserved i
      rw [Function.update_apply]
      split_ifs with h
      · exact (hne i hi).symm
      · exact fun e => h (hinj k hk i hi e)
  · rintro s ⟨⟨hh, he, ht⟩, hI⟩
    obtain ⟨t, hq⟩ := atHead_iff.mp hh
    have hnd := hI.2.2.2.1
    rw [hq] at hnd
    refine ⟨?_, ?_⟩
    · change i ∉ s.queue.tail
      rw [hq]
      exact (List.nodup_cons.mp hnd).1
    · change s.tmp i = Function.update s.reserved i s.lone i
      rw [Function.update_self, ht]
  · rintro s ⟨⟨hh, he, ht⟩, hc, hl, hw, hnd, hlt, hinj, hne⟩ j hj hji
    have hne' : s.reserved j ≠ s.myptr i := fun e => hji (hinj j hj i hi (e.trans he))
    refine ⟨rfl, rfl, rfl, Function.update_of_ne hji _ _, QueueContract.tail ?_, ?_⟩
    · obtain ⟨t, hq⟩ := atHead_iff.mp hh
      rw [hq, atHead_iff]
      rintro ⟨_, hjt⟩
      exact hji (List.cons.inj hjt).1.symm
    · change (Function.update s.heap (s.myptr i) ⟨false⟩
        (Function.update s.reserved i s.lone j)).wait = (s.heap (s.reserved j)).wait
      rw [Function.update_of_ne hji, Function.update_of_ne hne']

/-- Taking the predecessor's node as the own (`rel_2`). -/
theorem rel2 :
    Comp.FTripleS rgpFamily false (relRTC (Rely N i)) (Guar N i) (RelMid i ∩ Invar N)
      (Comp.update (takePrev i) : Comp C Unit) (fun _ => true) fun _ => Mid0 i ∩ Invar N :=
  step_rg stable_relMid stable_mid0 (fun _ h => h.2)
    (fun s ⟨⟨hq, ht⟩, _⟩ => ⟨hq, by
      change Function.update s.myptr i (s.tmp i) i = s.reserved i
      rw [Function.update_self, ht]⟩)
    fun _ _ _ _ hji => ⟨Function.update_of_ne hji _ _, rfl, rfl, rfl, QueueContract.refl _ _, rfl⟩

end Steps

/-! ### Acquire -/

section Proofs

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set St)] [SyncSteps C St]

/-- Acquiring, taking a step. -/
theorem acquire_rgS (i : ℕ) (hi : i < N) :
    Comp.FTripleS rgpFamily false (relRTC (Rely N i)) (Guar N i) (Mid0 i ∩ Invar N)
      (acquire i : Comp C Unit) (fun _ => true) fun _ => Mid4 i ∩ Invar N :=
  (acq1 hi).bind fun _ =>
    (Comp.RGPTriple.of_stepping (acq2 hi)).bind fun _ => (Comp.RGPTriple.of_stepping acq3).bind fun _ => acq4

/-- Acquiring (`acq_combined`): from not queued, to holding the lock. -/
theorem acquire_rg (i : ℕ) (hi : i < N) :
    Comp.RGPTriple (relRTC (Rely N i)) (Guar N i) (Mid0 i ∩ Invar N) (acquire i : Comp C Unit)
      fun _ => Mid4 i ∩ Invar N :=
  Comp.RGPTriple.of_stepping (acquire_rgS N i hi)

/-- Releasing (`rel_combined`): from holding the lock, to not queued. -/
theorem release_rg (i : ℕ) (hi : i < N) :
    Comp.RGPTriple (relRTC (Rely N i)) (Guar N i) (Mid4 i ∩ Invar N) (release i : Comp C Unit)
      fun _ => Mid0 i ∩ Invar N :=
  (Comp.RGPTriple.of_stepping (rel1 hi)).bind fun _ => Comp.RGPTriple.of_stepping rel2

/-- A thread (`clhs_local_loop`): from not queued, it keeps to its guarantee forever. -/
theorem worker_rg (i : ℕ) (hi : i < N) :
    Comp.RGPTriple (relRTC (Rely N i)) (Guar N i) (Mid0 i ∩ Invar N) (worker i : Comp C Unit)
      fun _ => ∅ := by
  unfold worker
  rw [Comp.RGPTriple.iff_fTriple]
  refine Comp.FTriple.bind (q₁ := fun _ => ∅) (Comp.FTriple.while_partial (C := C) _
    (I := fun _ => Mid0 i ∩ Invar N) (fun _ => ?_) ()) fun _ => Comp.FTriple.pure subset_rfl
  exact Comp.FTripleS.bind (acquire_rgS N i hi) fun _ =>
    (release_rg N i hi).bind fun _ => Comp.FTriple.pure (F := rgpFamily) subset_rfl

/-! ### All the threads (`clhs__global`) -/

/-- Doing nothing is what every thread relies on. -/
theorem diagonal_le_rely (k : ℕ) : Set.diagonal St ⊆ Rely N k := by
  rintro ⟨x, y⟩ h
  change x = y at h
  subst h
  exact ⟨⟨rfl, rfl, rfl, rfl, QueueContract.refl _ _, rfl⟩, id⟩

/-- One thread's guarantee is what every other relies on. -/
theorem guar_le_rely {j k : ℕ} (hk : k < N) (hjk : j ≠ k) : Guar N j ⊆ Rely N k := by
  rintro ⟨x, y⟩ (h | ⟨hx, hy, hc⟩)
  · exact diagonal_le_rely N k (show x = y from h.symm)
  · exact ⟨hc k hk (Ne.symm hjk), fun _ => hy⟩

/-- The start establishes the invariant (`init_invar`), and every thread starts not queued. -/
theorem init_pre (s : St) (hs : s ∈ Init N) : ∀ j < N, s ∈ Mid0 j ∩ Invar N := by
  obtain ⟨hq, htl, htN, hw, hp⟩ := hs
  intro j hj
  refine ⟨⟨by simp [hq], by rw [(hp j hj).1, (hp j hj).2]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hq, htl]
  · rw [← htl]; exact hw
  · simp [hq]
  · simp [hq]
  · simp [hq]
  · intro a ha b hb hab
    rwa [(hp a ha).2, (hp b hb).2] at hab
  · intro a ha
    rw [(hp a ha).2, ← htl, htN]
    exact Nat.ne_of_lt ha

/-- **The CLH lock** (`clhs__global`): `N` threads, each acquiring and releasing forever, from the
start, with nothing else running, keep to their guarantees; none ever ends. -/
theorem clh (hN : 0 < N) :
    Comp.RGPTriple (Set.diagonal St) Set.univ (Init N) (Comp.parN worker N : Comp C Unit)
      fun _ => ∅ := by
  have h := Comp.RGPTriple.parN (N := N) (m := worker (C := C))
    (R := fun i => relRTC (Rely N i)) (G := Guar N) (P := fun i => Mid0 i ∩ Invar N)
    (Q := fun _ => ∅) (fun i hi => worker_rg N i hi)
    (fun i _ => (diagonal_le_rely N i).trans (subset_relRTC _))
    (fun _ _ _ hk hjk => (guar_le_rely N hk hjk).trans (subset_relRTC _)) N le_rfl
  refine Comp.STriple.conseq (fun s hs => init_pre N s hs) (fun _ => rgp_mono ?_)
    (h.mono_rg (fun x hx => Or.inl hx) (Set.subset_univ _))
  rintro _ h
  exact h 0 hN

end Proofs

end Showcase.CLH
