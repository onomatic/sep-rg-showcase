import RGAlgebra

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
each kept by the rely (`step_rg`, Isabelle's `rg_basic_inv`), the spin loop by its exit
condition (`spin_rg`, `rg_spinloop`), and the threads composed by the rely-guarantee rule for
parallel composition, here by induction on the number of threads (`threads_rg`).

Differences from the Isabelle: pointers are addresses, since CLH never uses a null one; the
number of threads is a parameter `N` rather than a constant; the guard of the spin loop is read
in one atomic step, as a `while` guard is evaluated in `HOL-Hoare_Parallel`.
-/

namespace Showcase.CLH

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra

/-! ### The queue contract (`RG_Locks.Concurrent_Queue_Contract`) -/

/-- The threads before `i` in the queue. -/
def prefixBefore (xs : List ℕ) (i : ℕ) : List ℕ := xs.takeWhile (· ≠ i)

/-- The threads after `i` in the queue. -/
def suffixAfter (xs : List ℕ) (i : ℕ) : List ℕ := (xs.dropWhile (· ≠ i)).tail

/-- `i` is at the head of the queue. -/
def AtHead (i : ℕ) (xs : List ℕ) : Prop := xs.head? = some i

/-- What thread `i` allows the others to do to the queue: only `i` adds or removes itself; those
before it may only leave, from the front, and others may only join, at the back. -/
def QueueContract (i : ℕ) (xs ys : List ℕ) : Prop :=
  (i ∈ xs ↔ i ∈ ys) ∧
    (i ∈ xs → i ∈ ys → prefixBefore ys i <:+ prefixBefore xs i ∧
      suffixAfter xs i <+: suffixAfter ys i)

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

theorem QueueContract.refl (i : ℕ) (xs : List ℕ) : QueueContract i xs xs :=
  ⟨Iff.rfl, fun _ _ => ⟨List.suffix_refl _, List.prefix_refl _⟩⟩

theorem QueueContract.trans {i : ℕ} {xs ys zs : List ℕ} (h₁ : QueueContract i xs ys)
    (h₂ : QueueContract i ys zs) : QueueContract i xs zs :=
  ⟨h₁.1.trans h₂.1, fun hx hz =>
    have hy := h₁.1.mp hx
    ⟨(h₂.2 hy hz).1.trans (h₁.2 hx hy).1, (h₁.2 hx hy).2.trans (h₂.2 hy hz).2⟩⟩

instance (i : ℕ) : SetRel.IsRefl (Rely N i) :=
  ⟨fun _ => ⟨⟨rfl, rfl, rfl, rfl, QueueContract.refl _ _, rfl⟩, id⟩⟩

instance (i : ℕ) : SetRel.IsTrans (Rely N i) :=
  ⟨fun _ _ _ ⟨⟨m₁, p₁, t₁, r₁, q₁, w₁⟩, i₁⟩ ⟨⟨m₂, p₂, t₂, r₂, q₂, w₂⟩, i₂⟩ =>
    ⟨⟨m₂.trans m₁, p₂.trans p₁, t₂.trans t₁, r₂.trans r₁, q₁.trans q₂, w₂.trans w₁⟩,
      fun h => i₂ (i₁ h)⟩⟩

instance (i : ℕ) : SetRel.IsRefl (Guar N i) := ⟨fun _ => Or.inl rfl⟩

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

/-- An atomic update of the state. -/
noncomputable def step (f : St → St) : Comp C Unit := Comp.atomic fun s => ((), f s)

/-- Spin until `free`, read atomically. -/
noncomputable def spin (free : St → Bool) : Comp C Unit := do
  repeat
    if ← Comp.atomic fun s => (free s, s) then break

/-- Acquire: mark the own node waiting, enqueue it, keep the predecessor, spin while it waits. -/
noncomputable def acquire (i : ℕ) : Comp C Unit := do
  step (markWaiting i)
  step (enqueue i)
  step (keepPrev i)
  spin fun s => !(s.heap (s.prev i)).wait

/-- Release: hand the lock over, and take the predecessor's node. -/
noncomputable def release (i : ℕ) : Comp C Unit := do
  step (handOver i)
  step (takePrev i)

/-- A thread: acquire and release, forever. -/
noncomputable def worker (i : ℕ) : Comp C Unit := do
  repeat
    acquire i
    release i

/-- Threads `0, …, n - 1` in parallel. -/
noncomputable def threads (m : ℕ → Comp C Unit) : ℕ → Comp C Unit
  | 0 => pure ()
  | n + 1 => do
    let _ ← Comp.par (m n) (threads m n)
    pure ()

end Program

/-! ### The two rules (`method_basic_inv`, `method_spinloop`) -/

section Rules

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set St)] [SyncSteps C St]
variable {N} {i : ℕ}

/-- An atomic step (`rg_basic_inv`): from `P`, which the rely keeps, it lands in `Q`, which the
rely keeps, keeping the invariant and every other thread's contract. It takes a step, as each
iteration of a loop that need not exit must (`Comp.FTripleS`). -/
theorem step_rg {P Q : Set St} {f : St → St} (hP : Stable (P ∩ Invar N) (Rely N i))
    (hQ : Stable (Q ∩ Invar N) (Rely N i)) (hinv : ∀ s ∈ P ∩ Invar N, f s ∈ Invar N)
    (hpost : ∀ s ∈ P ∩ Invar N, f s ∈ Q)
    (hguar : ∀ s ∈ P ∩ Invar N, ∀ j < N, j ≠ i → (s, f s) ∈ Contract j) :
    Comp.FTripleS rgpFamily false (Rely N i) (Guar N i) (P ∩ Invar N) (step f : Comp C Unit)
      (fun _ => true) fun _ => Q ∩ Invar N := by
  refine Comp.sTriple_iff_le_wp.mpr ((rgpFamily.test_le _ _ _).trans ((rgpFamily.mono id ?_).trans
    (rgpFamily.le_wp_atomic_guarded (s := true) (fun x hx => Or.inl hx.symm)
      fun _ => {x | x.2 ∈ Q ∩ Invar N})))
  rintro ⟨a, b⟩ ⟨hab, hb⟩
  change b = a at hab
  subst hab
  refine ⟨fun _ y ⟨_, c, ⟨d, hd, hdc⟩, hcy⟩ => ?_, fun y hy => ?_⟩
  · obtain rfl : f d = c := (Prod.mk.inj hdc).2
    have hd' := hP _ hd hb
    exact hQ (f d, y) hcy ⟨hpost _ hd', hinv _ hd'⟩
  · have hy' := hP _ hy hb
    exact Or.inr ⟨hy'.2, hinv _ hy', hguar _ hy'⟩

/-- A spin loop (`rg_spinloop`): from `P`, which the rely keeps, it ends, if it ends, where the
condition read holds, which with `P` gives `Q`, which the rely keeps. -/
theorem spin_rg {P Q : Set St} {free : St → Bool} (hP : Stable (P ∩ Invar N) (Rely N i))
    (hQ : Stable (Q ∩ Invar N) (Rely N i)) (hpost : ∀ s ∈ P ∩ Invar N, free s = true → s ∈ Q) :
    Comp.RGPTriple (Rely N i) (Guar N i) (P ∩ Invar N) (spin free : Comp C Unit)
      fun _ => Q ∩ Invar N := by
  unfold spin
  rg_vcgen [fun _ _ => rgp (Rely N i) (Guar N i) {p | p.1 ∈ P ∩ Invar N → p.2 ∈ Q ∩ Invar N}]
  case step =>
    refine fun s => ⟨?_, fun _ _ => Or.inl rfl⟩
    rintro a y ⟨-, b, ⟨c, hc, hb⟩, hy⟩
    obtain ⟨rfl, hcb⟩ := Prod.mk.inj hb
    obtain rfl : c = b := hcb
    refine ⟨fun ha hs => ?_, fun _ y₁ ⟨_, h⟩ hs => h (hP _ hy (hP _ hc hs))⟩
    have hc' := hP _ hc hs
    exact hQ _ hy ⟨hpost _ hc' ha, hc'.2⟩
  case vc => exact fun s hs y ⟨_, h⟩ => h hs

end Rules

/-! ### Lemmas on the queue (`Concurrent_Queue_Contract`) -/

theorem prefixBefore_cons_self (i : ℕ) (t : List ℕ) : prefixBefore (i :: t) i = [] := by
  simp [prefixBefore]

theorem atHead_iff {i : ℕ} {xs : List ℕ} : AtHead i xs ↔ ∃ t, xs = i :: t := by
  cases xs <;> simp [AtHead, eq_comm]

/-- Others never take the head from `i` (`stable_at_head`). -/
theorem QueueContract.atHead {i : ℕ} {xs ys : List ℕ} (h : QueueContract i xs ys)
    (hx : AtHead i xs) : AtHead i ys := by
  obtain ⟨t, rfl⟩ := atHead_iff.mp hx
  have hy := h.1.mp (List.mem_cons_self ..)
  have hp := (h.2 (List.mem_cons_self ..) hy).1
  rw [prefixBefore_cons_self, List.suffix_nil] at hp
  obtain _ | ⟨a, u⟩ := ys
  · simp at hy
  · by_cases ha : a = i
    · subst ha; exact atHead_iff.mpr ⟨u, rfl⟩
    · simp [prefixBefore, ha] at hp

theorem append_singleton_split {i x : ℕ} : ∀ {xs : List ℕ}, i ∈ xs →
    prefixBefore (xs ++ [x]) i = prefixBefore xs i ∧
      suffixAfter (xs ++ [x]) i = suffixAfter xs i ++ [x]
  | a :: t, h => by
    by_cases ha : a = i
    · subst ha; simp [prefixBefore, suffixAfter]
    · have ht : i ∈ t := by simpa [Ne.symm ha] using h
      have := append_singleton_split (x := x) ht
      simp_all [prefixBefore, suffixAfter]

/-- Joining at the back keeps another thread's contract (`queue_contract_enq`). -/
theorem QueueContract.enq {i x : ℕ} {xs : List ℕ} (hx : i ≠ x) :
    QueueContract i xs (xs ++ [x]) := by
  refine ⟨by simp [hx], fun hi _ => ?_⟩
  rw [(append_singleton_split hi).1, (append_singleton_split hi).2]
  exact ⟨List.suffix_refl _, List.prefix_append _ _⟩

/-- The head leaving keeps the contract of every thread not at the head (`queue_contract_tl`). -/
theorem QueueContract.tail {i : ℕ} {xs : List ℕ} (h : ¬AtHead i xs) :
    QueueContract i xs xs.tail := by
  obtain _ | ⟨a, t⟩ := xs
  · exact QueueContract.refl _ _
  have ha : a ≠ i := fun e => h (atHead_iff.mpr ⟨t, e ▸ rfl⟩)
  refine ⟨by simp [Ne.symm ha], fun _ _ => ⟨?_, ?_⟩⟩
  · simp only [prefixBefore, List.tail_cons, List.takeWhile_cons, ne_eq, ha, not_false_eq_true,
      decide_true]
    exact List.suffix_cons _ _
  · simp [suffixAfter, ha]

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
    Comp.FTripleS rgpFamily false (Rely N i) (Guar N i) (Mid0 i ∩ Invar N)
      (step (markWaiting i) : Comp C Unit) (fun _ => true) fun _ => Mid1 i ∩ Invar N := by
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
    Comp.FTripleS rgpFamily false (Rely N i) (Guar N i) (Mid1 i ∩ Invar N)
      (step (enqueue i) : Comp C Unit) (fun _ => true) fun _ => Mid2 i ∩ Invar N := by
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
    Comp.FTripleS rgpFamily false (Rely N i) (Guar N i) (Mid2 i ∩ Invar N)
      (step (keepPrev i) : Comp C Unit) (fun _ => true) fun _ => Mid3 i ∩ Invar N :=
  step_rg stable_mid2 stable_mid3 (fun _ h => h.2)
    (fun _ ⟨⟨hq, he⟩, _⟩ => ⟨hq, he, Function.update_self _ _ _⟩)
    fun _ _ _ _ hji => ⟨rfl, rfl, Function.update_of_ne hji _ _, rfl, QueueContract.refl _ _, rfl⟩

/-- Spinning until the predecessor's node is free (`acq_4`): then `i` is at the head, and its
predecessor is the spare node. -/
theorem acq4 :
    Comp.RGPTriple (Rely N i) (Guar N i) (Mid3 i ∩ Invar N)
      (spin (fun s => !(s.heap (s.prev i)).wait) : Comp C Unit) fun _ => Mid4 i ∩ Invar N := by
  refine spin_rg stable_mid3 stable_mid4 fun s ⟨⟨hq, he, ht⟩, hI⟩ hfree => ?_
  have hw : (s.heap (s.prev i)).wait = false := by simpa using hfree
  have hh := atHead_of_not_wait _ hI hq hw
  obtain ⟨t, hqt⟩ := atHead_iff.mp hh
  exact ⟨hh, he, by rw [ht, prev_head hI.1 hqt]⟩

/-- Handing over (`rel_1`): the own node is freed and becomes the spare one, the spare one,
the predecessor's, becomes the own, and `i` leaves the head of the queue. -/
theorem rel1 (hi : i < N) :
    Comp.FTripleS rgpFamily false (Rely N i) (Guar N i) (Mid4 i ∩ Invar N)
      (step (handOver i) : Comp C Unit) (fun _ => true) fun _ => RelMid i ∩ Invar N := by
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
    Comp.FTripleS rgpFamily false (Rely N i) (Guar N i) (RelMid i ∩ Invar N)
      (step (takePrev i) : Comp C Unit) (fun _ => true) fun _ => Mid0 i ∩ Invar N :=
  step_rg stable_relMid stable_mid0 (fun _ h => h.2)
    (fun s ⟨⟨hq, ht⟩, _⟩ => ⟨hq, by
      change Function.update s.myptr i (s.tmp i) i = s.reserved i
      rw [Function.update_self, ht]⟩)
    fun _ _ _ _ hji => ⟨Function.update_of_ne hji _ _, rfl, rfl, rfl, QueueContract.refl _ _, rfl⟩

end Steps

/-! ### Acquire -/

section Proofs

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set St)] [SyncSteps C St]

/-- A step taken, as plain partial triples. -/
theorem stepped {P : Set St} {m : Comp C Unit} {Q : Set St}
    (h : Comp.FTripleS rgpFamily false (Rely N i) (Guar N i) P m (fun _ => true) fun _ => Q) :
    Comp.RGPTriple (Rely N i) (Guar N i) P m fun _ => Q :=
  h.mono_flag fun _ => rfl

/-- Acquiring, taking a step. -/
theorem acquire_rgS (i : ℕ) (hi : i < N) :
    Comp.FTripleS rgpFamily false (Rely N i) (Guar N i) (Mid0 i ∩ Invar N)
      (acquire i : Comp C Unit) (fun _ => true) fun _ => Mid4 i ∩ Invar N :=
  (acq1 hi).bind fun _ =>
    (stepped N (acq2 hi)).bind fun _ => (stepped N acq3).bind fun _ => acq4

/-- Acquiring (`acq_combined`): from not queued, to holding the lock. -/
theorem acquire_rg (i : ℕ) (hi : i < N) :
    Comp.RGPTriple (Rely N i) (Guar N i) (Mid0 i ∩ Invar N) (acquire i : Comp C Unit)
      fun _ => Mid4 i ∩ Invar N :=
  (acquire_rgS N i hi).mono_flag fun _ => rfl

/-- Releasing (`rel_combined`): from holding the lock, to not queued. -/
theorem release_rg (i : ℕ) (hi : i < N) :
    Comp.RGPTriple (Rely N i) (Guar N i) (Mid4 i ∩ Invar N) (release i : Comp C Unit)
      fun _ => Mid0 i ∩ Invar N :=
  (stepped N (rel1 hi)).bind fun _ => stepped N rel2

/-- A thread (`clhs_local_loop`): from not queued, it keeps to its guarantee forever. -/
theorem worker_rg (i : ℕ) (hi : i < N) :
    Comp.RGPTriple (Rely N i) (Guar N i) (Mid0 i ∩ Invar N) (worker i : Comp C Unit)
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

/-- Returning, as a partial triple. -/
theorem pure_rg {r g : Set (St × St)} {p q : Set St} (h : p ⊆ q) :
    Comp.RGPTriple r g p (pure () : Comp C Unit) fun _ => q :=
  Comp.FTriple.pure (F := rgpFamily) h

/-- What threads `n, …, N - 1`, not yet composed, may do. -/
def Env (n : ℕ) : Set (St × St) := Set.diagonal St ∪ {x | ∃ k, n ≤ k ∧ k < N ∧ x ∈ Guar N k}

/-- What threads `0, …, n - 1` do. -/
def Guars (n : ℕ) : Set (St × St) := {x | ∃ k < n, x ∈ Guar N k}

/-- Threads `0, …, n - 1`, each from not queued, relying on the others and on threads
`n, …, N - 1`, keep to their guarantees forever. -/
theorem threads_rg : ∀ n ≤ N,
    Comp.RGPTriple (Env N n) (Guars N n) {s | ∀ j < n, s ∈ Mid0 j ∩ Invar N}
      (threads worker n : Comp C Unit) fun _ => {_s | n = 0}
  | 0, _ => pure_rg fun _ _ => (rfl : 0 = 0)
  | n + 1, hn => by
    have hnN : n < N := hn
    have h := Comp.RGPTriple.par (r := Env N (n + 1)) (g := Guars N (n + 1))
      (worker_rg N n hnN) (threads_rg n (Nat.le_of_lt hnN)) ?_ ?_ ?_
    · have h' := h.bind fun _ => pure_rg (q := {_s | n + 1 = 0}) fun _ ⟨h, _⟩ => h.elim
      have hp : {s | ∀ j < n + 1, s ∈ Mid0 j ∩ Invar N} ⊆
          (Mid0 n ∩ Invar N) ∩ {s | ∀ j < n, s ∈ Mid0 j ∩ Invar N} := fun _ hs =>
        ⟨hs n (Nat.lt_succ_self n), fun j hj => hs j (Nat.lt_succ_of_lt hj)⟩
      exact Comp.STriple.conseq hp (fun _ => le_rfl) h'
    · rintro x ((hx | ⟨k, hk, hkN, hx⟩) | ⟨k, hk, hx⟩)
      · exact diagonal_le_rely N n hx
      · exact guar_le_rely N hnN (by omega) hx
      · exact guar_le_rely N hnN (by omega) hx
    · rintro x ((hx | ⟨k, hk, hkN, hx⟩) | hx)
      · exact Or.inl hx
      · exact Or.inr ⟨k, by omega, hkN, hx⟩
      · exact Or.inr ⟨n, le_rfl, hnN, hx⟩
    · rintro x (hx | ⟨k, hk, hx⟩)
      · exact ⟨n, Nat.lt_succ_self n, hx⟩
      · exact ⟨k, by omega, hx⟩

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
    Comp.RGPTriple (Set.diagonal St) Set.univ (Init N) (threads worker N : Comp C Unit)
      fun _ => ∅ := by
  refine Comp.STriple.conseq (fun s hs => init_pre N s hs) (fun _ => rgp_mono ?_)
    ((threads_rg N N le_rfl).mono_rg (fun x hx => Or.inl hx) (Set.subset_univ _))
  rintro _ h
  exact absurd h (Nat.pos_iff_ne_zero.mp hN)

end Proofs

end Showcase.CLH
