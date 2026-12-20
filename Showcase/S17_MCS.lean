import RGAlgebra
import Showcase.Queue

/-!
# 17. The MCS lock, ported from the AFP

The intermediate version of the MCS queue lock (theory `MCS_0` of the AFP entry
*Rely-Guarantee Verification of the CLH and MCS Locks*, Colvin, Heiner, Höfner, Su, 2026, BSD
2-Clause), ported as S16 ports CLH: the same state, invariant, rely and guarantee, the same
assertions between atomic steps, and the same theorems.

MCS keeps the queue's order in the threads themselves: a thread joining records its predecessor
and tells it it is there (`knows_succ`); releasing, a thread that is last empties the queue in
one compare-and-swap, and otherwise waits until its successor has told it, then dequeues itself
and frees the successor. The intermediate version keeps that protocol and abstracts the heap
away: the queue is a list of threads.

Unlike CLH's, the rely is not the others' guarantee read backwards: a thread relies on its
predecessor not leaving before it knows of it (`mcs0_rely_head`), and guarantees, of its own
`knows_succ`, only that it clears it out of the queue. The others' guarantees imply each
thread's rely only between states of the invariant (`guar_le_rely`). Nor is the rely
transitive: each triple is proved under its reflexive and transitive closure, which allows the
same environment, from assertions it keeps step by step, as in `HOL-Hoare_Parallel`.

* `acquire_rg`: from not queued, a thread ends at the head (`mcs0_acq_overall`).
* `release_rg`: from the head, it ends not queued (`mcs0_rel_overall`).
* `worker_rg`: acquiring and releasing forever (`mcs0_local_loop`).
* `mcs0`: `N` threads doing so in parallel from the start keep to their guarantees
  (`mcs0_global`).

The concrete version (theory `MCS_2`, namespace `V2`) puts the queue on the heap: each thread
owns a node with its flag and a pointer to its successor's node, and the tail points to the last
node; the queue of threads becomes ghost state, tied to the heap by three more clauses of the
invariant (the tail, the `next` pointers, and threads owning different nodes). Releasing reads
the successor's pointer; with none, a compare-and-swap on the tail empties the queue, and if that
fails, a successor is joining, so it reads the pointer until it is set. Its theorems are those
of the intermediate version (`V2.acquire_rg`, `V2.release_rg`, `V2.worker_rg`, `V2.mcs2`).

The proofs use rg-algebra's rules for programs of atomic steps (`RGAlgebra.AtomicRG`):
`Comp.FTripleS.update`, `Comp.RGPTriple.check`, `Comp.RGPTriple.spinUntil`,
`Comp.RGPTriple.loopUntil` and `Comp.RGPTriple.parN`; the queue lemmas are `Showcase.Queue`'s.
The first `IF` block of `mcs2_rel` is named (`V2.casOrWait`), so that the second follows it as a
separate block rather than a join point of Lean's `do` notation.
-/

namespace Showcase.MCS

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra
open Showcase.Queue

/-! ## The intermediate version (`MCS_0`)

The queue is a list of threads, as in the abstract queue lock; each thread has a flag it waits
on, its predecessor when it joined, and whether its successor has told it it is there
(`knows_succ`). Releasing, a thread that is last empties the queue in one compare-and-swap;
otherwise it waits until its successor has told it, then dequeues itself and frees the
successor's flag. -/

namespace V0

/-- The state (`mcs0_state`). -/
structure St where
  knowsSucc : ℕ → Bool
  wait : ℕ → Bool
  prev : ℕ → Option ℕ
  queue : List ℕ
  casResult : ℕ → Bool

variable (N : ℕ)

/-- The start (`mcs0_init`). -/
def Init : Set St := {s | s.queue = [] ∧ ∀ i, s.prev i = none}

/-- The invariant's main part (`mcs0_inv_prev`): a queued thread without a predecessor is at the
head; with one, it waits exactly when not at the head; and its predecessor in the queue is the
one it recorded. -/
def InvPrev : Set St :=
  {s | ∀ i, s.prev i ≠ some i ∧ (i ∈ s.queue →
    (s.prev i = none → AtHead i s.queue) ∧
    (s.prev i ≠ none ↔ (s.wait i = true ↔ ¬AtHead i s.queue)) ∧
    ∀ h, Adj h i s.queue → s.prev i = some h)}

/-- The last thread has no successor to know of (`mcs0_inv_last`). -/
def InvLast : Set St := {s | ∀ l, s.queue.getLast? = some l → s.knowsSucc l = false}

/-- The queue is of distinct threads (`mcs0_inv_queue`). -/
def InvQueue : Set St := {s | s.queue.Nodup ∧ ∀ i ∈ s.queue, i < N}

/-- The invariant (`mcs0_invar`). -/
def Invar : Set St := {s | s ∈ InvPrev ∧ s ∈ InvLast ∧ s ∈ InvQueue N}

/-- A thread's flag is freed only by its predecessor leaving, making it the head
(`mcs0_contract_wait`). -/
def WaitContract (i : ℕ) (p : St × St) : Prop :=
  p.1.wait i ≠ p.2.wait i → i ∈ p.1.queue ∧ ¬AtHead i p.1.queue ∧ AtHead i p.2.queue ∧
    p.1.wait i = true ∧ p.2.wait i = false

/-- What the others promise thread `i` (`mcs0_contract_locals_id`, `mcs0_contract_queue`,
`mcs0_contract_wait`). -/
def Contract (i : ℕ) : Set (St × St) :=
  {p | p.2.prev i = p.1.prev i ∧ p.2.casResult i = p.1.casResult i ∧
    QueueContract i p.1.queue p.2.queue ∧ WaitContract i p}

/-- Thread `i`'s rely (`mcs0_rely`): the contract; its `knows_succ` set only once it has a
successor (`mcs0_rely_knows_succ`); its predecessor's left alone (`mcs0_rely_prev`); and a
predecessor that does not yet know of it does not leave (`mcs0_rely_head`). -/
def RelyRaw (i : ℕ) : Set (St × St) :=
  {p | p ∈ Contract i ∧
    (p.1.knowsSucc i ≠ p.2.knowsSucc i →
      i ∈ p.2.queue ∧ p.2.queue.getLast? ≠ some i ∧ p.1.knowsSucc i = false) ∧
    (∀ h, Adj h i p.1.queue → p.1.knowsSucc h = p.2.knowsSucc h) ∧
    (∀ h, Adj h i p.1.queue → p.1.knowsSucc h = false → Adj h i p.2.queue)}

/-- Thread `i`'s guarantee (`mcs0_guar`): every other thread's contract; its own `knows_succ`
cleared only out of the queue, and only its predecessor's set (`mcs0_guar_knows_succ`); and not
leaving before knowing of its successor (`mcs0_guar_head`). -/
def GuarRaw (i : ℕ) : Set (St × St) :=
  {p | (∀ j, j ≠ i → p ∈ Contract j) ∧
    (p.1.knowsSucc i ≠ p.2.knowsSucc i → i ∉ p.1.queue ∧ p.2.knowsSucc i = false) ∧
    (∀ h, h ≠ i → p.2.knowsSucc h ≠ p.1.knowsSucc h →
      p.1.knowsSucc h = false ∧ p.2.knowsSucc h = true ∧ p.1.prev i = some h ∧
        Adj h i p.1.queue) ∧
    (∀ j, Adj i j p.1.queue → p.1.knowsSucc i = false → Adj i j p.2.queue)}

/-- The rely, keeping the invariant (`lift_rely`). -/
def Rely (i : ℕ) : Set (St × St) := {p | p ∈ RelyRaw i ∧ (p.1 ∈ Invar N → p.2 ∈ Invar N)}

/-- The guarantee, between states of the invariant (`lift_guar`). -/
def Guar (i : ℕ) : Set (St × St) :=
  {p | p.2 = p.1 ∨ p.1 ∈ Invar N ∧ p.2 ∈ Invar N ∧ p ∈ GuarRaw i}

theorem diagonal_le_guar (i : ℕ) : Set.diagonal St ⊆ Guar N i := fun _ h => Or.inl h.symm

/-! ### The program -/

/-- `knows_succ[i] := False` -/
def clearKnows (i : ℕ) (s : St) : St := { s with knowsSucc := Function.update s.knowsSucc i false }

/-- `wait[i] := True` -/
def setWait (i : ℕ) (s : St) : St := { s with wait := Function.update s.wait i true }

/-- `⟨ prev[i] := opt_last queue ; queue := queue @ [i] ⟩` -/
def swap (i : ℕ) (s : St) : St :=
  { s with prev := Function.update s.prev i s.queue.getLast?, queue := s.queue ++ [i] }

/-- `knows_succ[prev[i]] := True` -/
def tellPrev (i : ℕ) (s : St) : St :=
  match s.prev i with
  | some h => { s with knowsSucc := Function.update s.knowsSucc h true }
  | none => s

/-- `aux_cas_result := False` -/
def clearCas (i : ℕ) (s : St) : St := { s with casResult := Function.update s.casResult i false }

/-- `⟨ IF opt_last queue = Some i THEN aux_cas_result := True ; queue := [] FI ⟩` -/
def cas (i : ℕ) (s : St) : St :=
  if s.queue.getLast? = some i then
    { s with casResult := Function.update s.casResult i true, queue := [] }
  else s

/-- `⟨ queue := tl queue ; wait[hd queue] := False ⟩` -/
def handOver (s : St) : St :=
  match s.queue.tail with
  | j :: t => { s with queue := j :: t, wait := Function.update s.wait j false }
  | [] => { s with queue := [] }

section Program

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set St)] [SyncSteps C St]

/-- Acquire. -/
noncomputable def acquire (i : ℕ) : Comp C Unit := do
  Comp.update (clearKnows i)
  Comp.update (setWait i)
  Comp.update (swap i)
  if ← Comp.check fun s => (s.prev i).isSome then
    Comp.update (tellPrev i)
    Comp.spinUntil fun s => !s.wait i

/-- Release. -/
noncomputable def release (i : ℕ) : Comp C Unit := do
  Comp.update (clearCas i)
  Comp.update (cas i)
  if ← Comp.check fun s => !s.casResult i then
    Comp.spinUntil fun s => s.knowsSucc i
    Comp.update handOver

/-- A thread: acquire and release, forever. -/
noncomputable def worker (i : ℕ) : Comp C Unit := do
  repeat
    acquire i
    release i

end Program

/-! ### The assertions between steps, and their stability -/

/-- Not queued. -/
def Out (i : ℕ) : Set St := {s | i ∉ s.queue}

/-- Not queued, not knowing of a successor. -/
def A1 (i : ℕ) : Set St := {s | i ∉ s.queue ∧ s.knowsSucc i = false}

/-- And waiting (`acq_post_init`). -/
def A2 (i : ℕ) : Set St := {s | i ∉ s.queue ∧ s.knowsSucc i = false ∧ s.wait i = true}

/-- Queued, waiting, the predecessor not yet told (`acq_post_swap`). -/
def A3 (i : ℕ) : Set St :=
  {s | i ∈ s.queue ∧ s.wait i = true ∧ ∀ h, Adj h i s.queue → s.knowsSucc h = false}

/-- Queued, the predecessor told (`acq_post_set_knows_succ`). -/
def A4 (i : ℕ) : Set St :=
  {s | i ∈ s.queue ∧ s.prev i ≠ none ∧ ∀ h, Adj h i s.queue → s.knowsSucc h = true}

/-- Holding the lock: at the head. -/
def Held (i : ℕ) : Set St := {s | AtHead i s.queue}

/-- At the head, before the compare-and-swap. -/
def R1 (i : ℕ) : Set St := {s | AtHead i s.queue ∧ s.casResult i = false}

/-- After the compare-and-swap (`cas_post`): out of the queue if it succeeded, at the head with
a successor if not. -/
def CasPost (i : ℕ) : Set St :=
  {s | (s.casResult i = true → i ∉ s.queue) ∧
    (s.casResult i = false → AtHead i s.queue ∧ ∃ j, Adj i j s.queue)}

/-- After the compare-and-swap failed, knowing of the successor. -/
def R2 (i : ℕ) : Set St :=
  {s | s ∈ CasPost i ∧ s.casResult i = false ∧ s.knowsSucc i = true}

variable {N} {i : ℕ}

/-- Stability from the rely's clauses, with the invariant at both ends. -/
theorem stable_of {P : Set St}
    (h : ∀ x y, (x, y) ∈ RelyRaw i → x ∈ Invar N → y ∈ Invar N → x ∈ P → y ∈ P) :
    Stable (P ∩ Invar N) (Rely N i) :=
  fun ⟨x, y⟩ ⟨hr, hI⟩ ⟨hx, hxI⟩ => ⟨h x y hr hxI (hI hxI) hx, hI hxI⟩

theorem stable_out : Stable (Out i ∩ Invar N) (Rely N i) :=
  stable_of fun _ _ ⟨⟨_, _, hq, _⟩, _⟩ _ _ hn h => hn (hq.1.mpr h)

theorem stable_a1 : Stable (A1 i ∩ Invar N) (Rely N i) :=
  stable_of fun _ _ ⟨⟨_, _, hq, _⟩, hk, _⟩ _ _ ⟨hn, hks⟩ => by
    have hn' : i ∉ _ := fun h => hn (hq.1.mpr h)
    refine ⟨hn', ?_⟩
    by_contra hc
    exact hn' (hk (by rw [hks]; exact fun e => hc e.symm)).1

theorem stable_a2 : Stable (A2 i ∩ Invar N) (Rely N i) :=
  stable_of fun x y hr hx hy ⟨hn, hks, hw⟩ => by
    obtain ⟨hn', hks'⟩ := (stable_a1 (N := N) (i := i) (x, y) ⟨hr, fun _ => hy⟩ ⟨⟨hn, hks⟩, hx⟩).1
    refine ⟨hn', hks', ?_⟩
    by_contra hc
    exact hn (hr.1.2.2.2 (by rw [hw]; exact fun e => hc e.symm)).1

/-- Queued and waiting, the predecessor not yet told, is kept (`acq_post_swap_stable`): a thread
not at the head has a predecessor, which does not leave before telling it, so it does not become
the head, and only that frees its flag. -/
theorem stable_a3 : Stable (A3 i ∩ Invar N) (Rely N i) :=
  stable_of fun x y ⟨⟨_, _, hq, hwc⟩, _, hpr, hhd⟩ _ hy ⟨hin, hw, hks⟩ => by
    have hny : y.queue.Nodup := hy.2.2.1
    refine ⟨hq.1.mp hin, ?_, fun h hh => ?_⟩
    · by_contra hc
      have hch := hwc (by rw [hw]; exact fun e => hc e.symm)
      obtain ⟨h, hh⟩ := exists_adj_of_not_atHead hin hch.2.1
      exact (hhd h hh (hks h hh)).not_atHead hny hch.2.2.1
    · have hx := QueueContract.adj_pred hq hny hh
      rw [← hpr h hx]
      exact hks h hx

theorem stable_a3_test (b : Bool) :
    Stable (A3 i ∩ {s | (s.prev i).isSome = b} ∩ Invar N) (Rely N i) := by
  rintro ⟨x, y⟩ hr ⟨⟨ha, hb⟩, hx⟩
  obtain ⟨ha', hy⟩ := stable_a3 _ hr ⟨ha, hx⟩
  refine ⟨⟨ha', ?_⟩, hy⟩
  change (y.prev i).isSome = b
  rw [hr.1.1.1]
  exact hb

/-- Queued, the predecessor told (`acq_post_set_knows_succ_stable`). -/
theorem stable_a4 : Stable (A4 i ∩ Invar N) (Rely N i) :=
  stable_of fun x y ⟨⟨hp, _, hq, _⟩, _, hpr, _⟩ _ hy ⟨hin, hpn, hks⟩ =>
    ⟨hq.1.mp hin, by rw [hp]; exact hpn, fun h hh => by
      have hx := QueueContract.adj_pred hq hy.2.2.1 hh
      rw [← hpr h hx]
      exact hks h hx⟩

/-- At the head (`at_head_stable`). -/
theorem stable_held : Stable (Held i ∩ Invar N) (Rely N i) :=
  stable_of fun _ _ ⟨⟨_, _, hq, _⟩, _⟩ _ _ hh => QueueContract.atHead hq hh

theorem stable_r1 : Stable (R1 i ∩ Invar N) (Rely N i) :=
  stable_of fun _ _ ⟨⟨_, hc, hq, _⟩, _⟩ _ _ ⟨hh, hcas⟩ =>
    ⟨QueueContract.atHead hq hh, by rw [hc]; exact hcas⟩

/-- After the compare-and-swap (`cas_post_stable`): others keep a thread's successor. -/
theorem stable_casPost : Stable (CasPost i ∩ Invar N) (Rely N i) :=
  stable_of fun x _ ⟨⟨_, hc, hq, _⟩, _⟩ hx _ ⟨h₁, h₂⟩ => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact fun hy => h₁ (by rw [← hc]; exact h) (hq.1.mpr hy)
    · obtain ⟨hh, j, hj⟩ := h₂ (by rw [← hc]; exact h)
      exact ⟨QueueContract.atHead hq hh, j, QueueContract.adj_succ hq hx.2.2.1 hj⟩

theorem stable_casPost_test (b : Bool) :
    Stable (CasPost i ∩ {s | (!s.casResult i) = b} ∩ Invar N) (Rely N i) := by
  rintro ⟨x, y⟩ hr ⟨⟨ha, hb⟩, hx⟩
  obtain ⟨ha', hy⟩ := stable_casPost _ hr ⟨ha, hx⟩
  refine ⟨⟨ha', ?_⟩, hy⟩
  change (!y.casResult i) = b
  rw [hr.1.1.2.1]
  exact hb

theorem stable_r2 : Stable (R2 i ∩ Invar N) (Rely N i) := by
  rintro ⟨x, y⟩ hr ⟨⟨hc, hcas, hks⟩, hx⟩
  obtain ⟨hc', hy⟩ := stable_casPost _ hr ⟨hc, hx⟩
  refine ⟨⟨hc', by rw [hr.1.1.2.1]; exact hcas, ?_⟩, hy⟩
  by_contra hne
  have := (hr.1.2.1 (by rw [hks]; exact fun e => hne e.symm)).2.2
  rw [hks] at this
  exact Bool.noConfusion this

/-! ### The steps -/

/-- A step that changes none of thread `j`'s variables keeps its contract. -/
theorem contract_same {j : ℕ} {s t : St} (hp : t.prev j = s.prev j)
    (hc : t.casResult j = s.casResult j) (hq : t.queue = s.queue) (hw : t.wait j = s.wait j) :
    (s, t) ∈ Contract j :=
  ⟨hp, hc, by rw [hq]; exact QueueContract.refl _ _, fun h => (h hw.symm).elim⟩

theorem tellPrev_of {s : St} {h : ℕ} (hp : s.prev i = some h) :
    tellPrev i s = { s with knowsSucc := Function.update s.knowsSucc h true } := by
  simp [tellPrev, hp]

theorem handOver_of {s : St} {j : ℕ} {t : List ℕ} (hq : s.queue.tail = j :: t) :
    handOver s = { s with queue := j :: t, wait := Function.update s.wait j false } := by
  simp [handOver, hq]

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set St)] [SyncSteps C St]

/-- `knows_succ[i] := False` (`mcs0_acq_ln1`). -/
theorem acq1 :
    Comp.FTripleS rgpFamily false (relRTC (Rely N i)) (Guar N i) (Out i ∩ Invar N)
      (Comp.update (clearKnows i) : Comp C Unit) (fun _ => true) fun _ => A1 i ∩ Invar N := by
  have hinv : ∀ s ∈ Out i ∩ Invar N, clearKnows i s ∈ Invar N := by
    rintro s ⟨hn, hP, hL, hQ⟩
    refine ⟨hP, fun l hl => ?_, hQ⟩
    change Function.update s.knowsSucc i false l = false
    rw [Function.update_apply]
    split_ifs with h
    · rfl
    · exact hL l hl
  refine Comp.FTripleS.update (diagonal_le_guar N i) stable_out stable_a1 hinv
    (fun s ⟨hn, _⟩ => ⟨hn, Function.update_self ..⟩) fun s hs => Or.inr ⟨hs.2, hinv s hs, ?_⟩
  refine ⟨fun j hj => contract_same rfl rfl rfl rfl, fun _ => ⟨hs.1, Function.update_self ..⟩,
    fun h hh hne => (hne (Function.update_of_ne hh _ _)).elim, fun _ hj _ => hj⟩

/-- `wait[i] := True` (`mcs0_acq_ln2`). -/
theorem acq2 :
    Comp.FTripleS rgpFamily false (relRTC (Rely N i)) (Guar N i) (A1 i ∩ Invar N)
      (Comp.update (setWait i) : Comp C Unit) (fun _ => true) fun _ => A2 i ∩ Invar N := by
  have hinv : ∀ s ∈ A1 i ∩ Invar N, setWait i s ∈ Invar N := by
    rintro s ⟨⟨hn, _⟩, hP, hL, hQ⟩
    refine ⟨fun k => ⟨(hP k).1, fun hk => ?_⟩, hL, hQ⟩
    have hki : k ≠ i := fun e => hn (e ▸ hk)
    have := (hP k).2 hk
    simpa only [setWait, Function.update_of_ne hki] using this
  refine Comp.FTripleS.update (diagonal_le_guar N i) stable_a1 stable_a2 hinv
    (fun s ⟨⟨hn, hk⟩, _⟩ => ⟨hn, hk, Function.update_self ..⟩)
    fun s hs => Or.inr ⟨hs.2, hinv s hs, ?_⟩
  exact ⟨fun j hj => contract_same rfl rfl rfl (Function.update_of_ne hj _ _),
    fun h => (h rfl).elim, fun _ _ hne => (hne rfl).elim, fun _ hj _ => hj⟩

theorem atHead_append {k i : ℕ} {q : List ℕ} (hq : q ≠ []) :
    AtHead k (q ++ [i]) ↔ AtHead k q := by
  simp [AtHead, List.head?_append_of_ne_nil _ hq]

/-- Joining the queue (`mcs0_acq_ln3`, `acq3_estinv`, `acq3_estpost`). -/
theorem acq3 (hi : i < N) :
    Comp.FTripleS rgpFamily false (relRTC (Rely N i)) (Guar N i) (A2 i ∩ Invar N)
      (Comp.update (swap i) : Comp C Unit) (fun _ => true) fun _ => A3 i ∩ Invar N := by
  have hlast : ∀ s ∈ A2 i ∩ Invar N, s.queue.getLast? ≠ some i :=
    fun s ⟨⟨hn, _⟩, _⟩ hl => hn (List.mem_of_getLast? hl)
  have hinv : ∀ s ∈ A2 i ∩ Invar N, swap i s ∈ Invar N := by
    rintro s hs
    obtain ⟨⟨hn, hks, hw⟩, hP, hL, hnd, hlt⟩ := hs
    refine ⟨fun k => ⟨?_, fun hk => ?_⟩, fun l hl => ?_, ?_, ?_⟩
    · change Function.update s.prev i s.queue.getLast? k ≠ some k
      rw [Function.update_apply]
      split_ifs with hki
      · subst hki; exact hlast s ⟨⟨hn, hks, hw⟩, hP, hL, hnd, hlt⟩
      · exact (hP k).1
    · change k ∈ s.queue ++ [i] at hk
      change (Function.update s.prev i s.queue.getLast? k = none → AtHead k (s.queue ++ [i])) ∧
        (Function.update s.prev i s.queue.getLast? k ≠ none ↔
          (s.wait k = true ↔ ¬AtHead k (s.queue ++ [i]))) ∧
        ∀ h, Adj h k (s.queue ++ [i]) → Function.update s.prev i s.queue.getLast? k = some h
      by_cases hki : k = i
      · subst hki
        rw [Function.update_self]
        refine ⟨fun he => ?_, ?_, fun h hh => ?_⟩
        · rw [List.getLast?_eq_none_iff.mp he]; rfl
        · rw [hw]
          rcases hq : s.queue with _ | ⟨a, t⟩
          · simp [AtHead]
          · have hne : s.queue ≠ [] := by simp [hq]
            rw [← hq, atHead_append hne]
            simp only [ne_eq, true_iff]
            exact ⟨fun _ hh => hn (by obtain ⟨u, hu⟩ := atHead_iff.mp hh; rw [hu]; simp),
              fun _ he => hne (List.getLast?_eq_none_iff.mp he)⟩
        · rcases adj_append hh with hh | ⟨hl, -⟩
          · exact absurd hh.mem.2 hn
          · exact hl
      · have hkq : k ∈ s.queue := by simpa [hki] using hk
        have hne : s.queue ≠ [] := List.ne_nil_of_mem hkq
        rw [Function.update_of_ne hki, atHead_append hne]
        obtain ⟨h₁, h₂, h₃⟩ := (hP k).2 hkq
        refine ⟨h₁, h₂, fun h hh => ?_⟩
        rcases adj_append hh with hh | ⟨-, rfl⟩
        · exact h₃ h hh
        · exact absurd rfl hki
    · change (s.queue ++ [i]).getLast? = some l at hl
      rw [List.getLast?_append, List.getLast?_singleton, Option.some_or] at hl
      obtain rfl := Option.some_inj.mp hl
      exact hks
    · change (s.queue ++ [i]).Nodup
      rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton _,
        by simpa using fun (a : ℕ) (ha : a ∈ s.queue) (e : a = i) => hn (e ▸ ha)⟩
    · intro k hk
      rcases List.mem_append.mp hk with hk | hk
      · exact hlt k hk
      · rw [List.mem_singleton.mp hk]; exact hi
  refine Comp.FTripleS.update (diagonal_le_guar N i) stable_a2 stable_a3 hinv ?_
    fun s hs => Or.inr ⟨hs.2, hinv s hs, ?_⟩
  · rintro s ⟨⟨hn, hks, hw⟩, hP, hL, hQ⟩
    refine ⟨List.mem_append_right _ (List.mem_singleton_self _), hw, fun h hh => ?_⟩
    rcases adj_append hh with hh | ⟨hl, -⟩
    · exact absurd hh.mem.2 hn
    · exact hL h hl
  · obtain ⟨⟨hn, _, _⟩, _⟩ := hs
    refine ⟨fun j hj => ⟨Function.update_of_ne hj _ _, rfl, QueueContract.enq hj,
      fun h => (h rfl).elim⟩, fun h => (h rfl).elim, fun _ _ hne => (hne rfl).elim,
      fun j hj => absurd hj.mem.1 hn⟩

/-- A queued thread that recorded a predecessor and still waits has that predecessor. -/
theorem adj_prev {s : St} (hs : s ∈ A3 i ∩ Invar N) {h : ℕ} (hp : s.prev i = some h) :
    Adj h i s.queue := by
  obtain ⟨⟨hin, hw, _⟩, hP, _⟩ := hs
  obtain ⟨-, h₂, h₃⟩ := (hP i).2 hin
  have hnh : ¬AtHead i s.queue := ((h₂.mp (by rw [hp]; exact Option.some_ne_none _)).mp hw)
  obtain ⟨h', hh'⟩ := exists_adj_of_not_atHead hin hnh
  rw [hp] at h₃
  obtain rfl := Option.some_inj.mp (h₃ h' hh')
  exact hh'

/-- `knows_succ[prev[i]] := True` (`mcs0_acq_ln5`). -/
theorem acq4 :
    Comp.FTripleS rgpFamily false (relRTC (Rely N i)) (Guar N i)
      (A3 i ∩ {s | (s.prev i).isSome = true} ∩ Invar N) (Comp.update (tellPrev i) : Comp C Unit)
      (fun _ => true) fun _ => A4 i ∩ Invar N := by
  have key : ∀ s ∈ A3 i ∩ {s | (s.prev i).isSome = true} ∩ Invar N,
      ∃ h, s.prev i = some h ∧ Adj h i s.queue := fun s ⟨⟨ha, hb⟩, hI⟩ => by
    obtain ⟨h, hp⟩ := Option.isSome_iff_exists.mp hb
    exact ⟨h, hp, adj_prev ⟨ha, hI⟩ hp⟩
  have hinv : ∀ s ∈ A3 i ∩ {s | (s.prev i).isSome = true} ∩ Invar N, tellPrev i s ∈ Invar N := by
    intro s hs
    obtain ⟨h, hp, hh⟩ := key s hs
    obtain ⟨_, hP, hL, hQ⟩ := hs
    rw [tellPrev_of hp]
    refine ⟨hP, fun l hl => ?_, hQ⟩
    change Function.update s.knowsSucc h true l = false
    rw [Function.update_of_ne (by rintro rfl; exact hh.not_last hQ.1 hl)]
    exact hL l hl
  refine Comp.FTripleS.update (diagonal_le_guar N i) (stable_a3_test true) stable_a4 hinv ?_
    fun s hs => Or.inr ⟨hs.2, hinv s hs, ?_⟩
  · intro s hs
    obtain ⟨h, hp, hh⟩ := key s hs
    obtain ⟨⟨⟨hin, _, _⟩, _⟩, _, _, hQ⟩ := hs
    rw [tellPrev_of hp]
    exact ⟨hin, by rw [hp]; exact Option.some_ne_none _, fun h' hh' => by
      rw [hh'.unique_left hQ.1 hh]; exact Function.update_self ..⟩
  · obtain ⟨h, hp, hh⟩ := key s hs
    obtain ⟨⟨⟨hin, _, hks⟩, _⟩, hP, _, hQ⟩ := hs
    have hhi : h ≠ i := fun e => (hP i).1 (e ▸ hp)
    rw [tellPrev_of hp]
    refine ⟨fun j _ => contract_same rfl rfl rfl rfl, fun hne => ?_, fun h' _ hne => ?_,
      fun _ hj _ => hj⟩
    · exact (hne (Function.update_of_ne (Ne.symm hhi) _ _).symm).elim
    · by_cases e : h' = h
      · subst e
        exact ⟨hks h' hh, Function.update_self .., hp, hh⟩
      · exact (hne (Function.update_of_ne e _ _)).elim

/-- Spinning until freed (`mcs0_acq_ln6`): a thread with a predecessor is freed only at the head. -/
theorem acq5 :
    Comp.RGPTriple (relRTC (Rely N i)) (Guar N i) (A4 i ∩ Invar N)
      (Comp.spinUntil (fun s => !s.wait i) : Comp C Unit) fun _ => Held i ∩ Invar N :=
  Comp.RGPTriple.spinUntil (diagonal_le_guar N i) stable_a4 stable_held
      fun s ⟨⟨hin, hpn, _⟩, hP, _⟩ hfree => by
    obtain ⟨-, h₂, -⟩ := (hP i).2 hin
    by_contra hh
    have := (h₂.mp hpn).mpr hh
    simp [this] at hfree

/-- Acquiring, taking a step (`mcs0_acq_overall`). -/
theorem acquire_rgS (hi : i < N) :
    Comp.FTripleS rgpFamily false (relRTC (Rely N i)) (Guar N i) (Out i ∩ Invar N)
      (acquire i : Comp C Unit) (fun _ => true) fun _ => Held i ∩ Invar N := by
  refine Comp.FTripleS.bind acq1 fun _ => (Comp.RGPTriple.of_stepping acq2).bind fun _ =>
    (Comp.RGPTriple.of_stepping (acq3 hi)).bind fun _ =>
      (Comp.RGPTriple.check (diagonal_le_guar N i) stable_a3_test).bind fun b => ?_
  cases b
  · exact Comp.RGPTriple.pure_unit fun s ⟨⟨⟨hin, _⟩, hb⟩, hI⟩ => ⟨((hI.1 i).2 hin).1
      (Option.not_isSome_iff_eq_none.mp (by simpa using hb)), hI⟩
  · exact (Comp.RGPTriple.of_stepping acq4).bind fun _ => acq5

/-- Acquiring: from not queued, to the head of the queue. -/
theorem acquire_rg (hi : i < N) :
    Comp.RGPTriple (relRTC (Rely N i)) (Guar N i) (Out i ∩ Invar N) (acquire i : Comp C Unit)
      fun _ => Held i ∩ Invar N :=
  Comp.RGPTriple.of_stepping (acquire_rgS hi)

/-- `aux_cas_result := False` (`mcs0_rel_ln1`). -/
theorem rel1 :
    Comp.RGPTriple (relRTC (Rely N i)) (Guar N i) (Held i ∩ Invar N)
      (Comp.update (clearCas i) : Comp C Unit) fun _ => R1 i ∩ Invar N :=
  Comp.RGPTriple.of_stepping <| Comp.FTripleS.update (diagonal_le_guar N i)
      stable_held stable_r1 (fun _ h => h.2)
    (fun _ ⟨hh, _⟩ => ⟨hh, Function.update_self ..⟩) fun _ hs => Or.inr ⟨hs.2, hs.2,
      fun _ hj => contract_same rfl (Function.update_of_ne hj _ _) rfl rfl,
      fun h => (h rfl).elim, fun _ _ hne => (hne rfl).elim, fun _ hj _ => hj⟩

/-- The compare-and-swap (`mcs0_rel_cas`): the last thread empties the queue. -/
theorem rel2 :
    Comp.RGPTriple (relRTC (Rely N i)) (Guar N i) (R1 i ∩ Invar N)
      (Comp.update (cas i) : Comp C Unit) fun _ => CasPost i ∩ Invar N := by
  have hinv : ∀ s ∈ R1 i ∩ Invar N, cas i s ∈ Invar N := by
    rintro s ⟨_, hI⟩
    unfold cas
    split_ifs
    · exact ⟨fun k => ⟨(hI.1 k).1, fun hk => absurd hk List.not_mem_nil⟩,
        fun l hl => by simp at hl, List.nodup_nil, fun k hk => absurd hk List.not_mem_nil⟩
    · exact hI
  refine Comp.RGPTriple.of_stepping <| Comp.FTripleS.update (diagonal_le_guar N i)
      stable_r1 stable_casPost hinv ?_ ?_
  · rintro s ⟨⟨hh, hc⟩, hI⟩
    unfold cas
    split_ifs with hl
    · exact ⟨fun _ => List.not_mem_nil, fun h => by simp at h⟩
    · refine ⟨fun h => by rw [hc] at h; exact Bool.noConfusion h, fun _ => ⟨hh, ?_⟩⟩
      obtain ⟨t, ht⟩ := atHead_iff.mp hh
      exact exists_adj_of_not_last (by rw [ht]; exact List.mem_cons_self ..) hl
  · intro s hs
    by_cases hl : s.queue.getLast? = some i
    · obtain ⟨⟨hh, _⟩, hI⟩ := hs
      have hq := eq_singleton_of_last hI.2.2.1 hh hl
      have he :
          cas i s = { s with casResult := Function.update s.casResult i true, queue := [] } := by
        simp only [cas, hl, ↓reduceIte]
      refine Or.inr ⟨hI, hinv s ⟨⟨hh, ‹_›⟩, hI⟩, ?_⟩
      rw [he]
      refine ⟨fun j hj => ⟨rfl, Function.update_of_ne hj _ _, ?_, fun h => (h rfl).elim⟩,
        fun h => (h rfl).elim, fun _ _ hne => (hne rfl).elim, fun j hj _ => ?_⟩
      · rw [hq]
        exact ⟨by simp [hj], fun _ h => absurd h List.not_mem_nil⟩
      · rw [hq] at hj
        rcases hj with ⟨-, h⟩ | h
        · simp at h
        · exact h.elim
    · exact Or.inl (by simp [cas, hl])

/-- Spinning until told of the successor (`mcs0_rel_while`). -/
theorem rel3 :
    Comp.RGPTriple (relRTC (Rely N i)) (Guar N i)
      (CasPost i ∩ {s | (!s.casResult i) = true} ∩ Invar N)
      (Comp.spinUntil (fun s => s.knowsSucc i) : Comp C Unit) fun _ => R2 i ∩ Invar N :=
  Comp.RGPTriple.spinUntil (diagonal_le_guar N i) (stable_casPost_test true) stable_r2
    fun _ ⟨⟨hc, hb⟩, _⟩ hk => ⟨hc, by simpa using hb, hk⟩

/-- Dequeuing and freeing the successor (`mcs0_rel_update_flag`). -/
theorem rel4 :
    Comp.RGPTriple (relRTC (Rely N i)) (Guar N i) (R2 i ∩ Invar N)
      (Comp.update handOver : Comp C Unit) fun _ => Out i ∩ Invar N := by
  -- The queue is `i :: j :: t`.
  have shape : ∀ s ∈ R2 i ∩ Invar N, ∃ j t, s.queue = i :: j :: t := by
    rintro s ⟨⟨⟨-, h₂⟩, hc, -⟩, hI⟩
    obtain ⟨hh, j, hj⟩ := h₂ hc
    obtain ⟨u, hu⟩ := atHead_iff.mp hh
    have := hj.head_tail hI.2.2.1 hh
    rw [hu] at this
    cases u with
    | nil => simp at this
    | cons b t => exact ⟨b, t, hu⟩
  -- Every queued thread after the head waits.
  have waits : ∀ s ∈ Invar N, ∀ k ∈ s.queue, ¬AtHead k s.queue → s.wait k = true := by
    intro s hI k hk hnh
    obtain ⟨h₁, h₂, -⟩ := (hI.1 k).2 hk
    have hpn : s.prev k ≠ none := fun hn => hnh (h₁ hn)
    exact (h₂.mp hpn).mpr hnh
  have hinv : ∀ s ∈ R2 i ∩ Invar N, handOver s ∈ Invar N := by
    intro s hs
    obtain ⟨j, t, hq⟩ := shape s hs
    have hI := hs.2
    obtain ⟨_, hP, hL, hnd, hlt⟩ := hs
    rw [handOver_of (by rw [hq]; rfl)]
    rw [hq] at hnd hlt
    have hiq : i ∉ j :: t := (List.nodup_cons.mp hnd).1
    refine ⟨fun k => ⟨(hP k).1, fun hk => ?_⟩, fun l hl => ?_, (List.nodup_cons.mp hnd).2,
      fun k hk => hlt k (List.mem_cons_of_mem _ hk)⟩
    · change k ∈ j :: t at hk
      have hki : k ≠ i := fun e => hiq (e ▸ hk)
      have hkq : k ∈ s.queue := by rw [hq]; exact List.mem_cons_of_mem _ hk
      have hnh : ¬AtHead k s.queue := by
        rw [hq, atHead_iff]; rintro ⟨_, he⟩; exact hki (List.cons.inj he).1.symm
      have hw := waits s hI k hkq hnh
      obtain ⟨h₁, h₂, h₃⟩ := (hP k).2 hkq
      have hpn : s.prev k ≠ none := fun hn => hnh (h₁ hn)
      change (s.prev k = none → AtHead k (j :: t)) ∧
        (s.prev k ≠ none ↔ (Function.update s.wait j false k = true ↔ ¬AtHead k (j :: t))) ∧
        ∀ h, Adj h k (j :: t) → s.prev k = some h
      refine ⟨fun hn => (hpn hn).elim, iff_of_true hpn ?_, fun h hh => h₃ h ?_⟩
      · by_cases hkj : k = j
        · subst hkj
          simp [AtHead]
        · rw [Function.update_of_ne hkj, hw]
          simp only [true_iff, AtHead, List.head?_cons, Option.some.injEq]
          exact fun e => hkj e.symm
      · rw [hq]; exact Or.inr hh
    · change (j :: t).getLast? = some l at hl
      exact hL l (by rw [hq, List.getLast?_cons_cons]; exact hl)
  refine Comp.RGPTriple.of_stepping <| Comp.FTripleS.update (diagonal_le_guar N i)
      stable_r2 stable_out hinv ?_
    fun s hs => Or.inr ⟨hs.2, hinv s hs, ?_⟩
  · intro s hs
    obtain ⟨j, t, hq⟩ := shape s hs
    rw [handOver_of (by rw [hq]; rfl)]
    have hnd := hs.2.2.2.1
    rw [hq] at hnd
    exact (List.nodup_cons.mp hnd).1
  · obtain ⟨j, t, hq⟩ := shape s hs
    obtain ⟨⟨_, _, hks⟩, hI⟩ := hs
    have hnd := hI.2.2.1
    rw [hq] at hnd
    have hji : j ≠ i := fun e => (List.nodup_cons.mp hnd).1 (e ▸ List.mem_cons_self ..)
    rw [handOver_of (by rw [hq]; rfl)]
    refine ⟨fun l hl => ⟨rfl, rfl, ?_, fun hne => ?_⟩, fun h => (h rfl).elim,
      fun _ _ hne => (hne rfl).elim, fun _ _ h => by rw [hks] at h; exact Bool.noConfusion h⟩
    · change QueueContract l s.queue (j :: t)
      have := QueueContract.tail (i := l) (xs := s.queue) (by
        rw [hq, atHead_iff]; rintro ⟨_, he⟩; exact hl (List.cons.inj he).1.symm)
      rw [hq] at this ⊢
      exact this
    · change s.wait l ≠ Function.update s.wait j false l at hne
      by_cases hlj : l = j
      · subst hlj
        have hkq : l ∈ s.queue := by rw [hq]; simp
        have hnh : ¬AtHead l s.queue := by
          rw [hq, atHead_iff]; rintro ⟨_, he⟩; exact hl (List.cons.inj he).1.symm
        exact ⟨hkq, hnh, by simp [AtHead], waits s hI l hkq hnh, Function.update_self ..⟩
      · exact (hne (Function.update_of_ne hlj _ _).symm).elim

/-- Releasing (`mcs0_rel_overall`): from the head, to not queued. -/
theorem release_rg :
    Comp.RGPTriple (relRTC (Rely N i)) (Guar N i) (Held i ∩ Invar N) (release i : Comp C Unit)
      fun _ => Out i ∩ Invar N := by
  refine rel1.bind fun _ => rel2.bind fun _ =>
    (Comp.RGPTriple.check (diagonal_le_guar N i) stable_casPost_test).bind fun b => ?_
  cases b
  · exact Comp.RGPTriple.pure_unit fun s ⟨⟨⟨h₁, _⟩, hb⟩, hI⟩ => ⟨h₁ (by simpa using hb), hI⟩
  · exact rel3.bind fun _ => rel4

/-- A thread (`mcs0_local_loop`): from not queued, it keeps to its guarantee forever. -/
theorem worker_rg (hi : i < N) :
    Comp.RGPTriple (relRTC (Rely N i)) (Guar N i) (Out i ∩ Invar N) (worker i : Comp C Unit)
      fun _ => ∅ := by
  unfold worker
  rw [Comp.RGPTriple.iff_fTriple]
  refine Comp.FTriple.bind (q₁ := fun _ => ∅) (Comp.FTriple.while_partial (C := C) _
    (I := fun _ => Out i ∩ Invar N) (fun _ => ?_) ()) fun _ => Comp.FTriple.pure subset_rfl
  exact Comp.FTripleS.bind (acquire_rgS hi) fun _ =>
    release_rg.bind fun _ => Comp.FTriple.pure (F := rgpFamily) subset_rfl

/-! ### All the threads (`mcs0_global`) -/

/-- Doing nothing is what every thread relies on. -/
theorem diagonal_le_rely (k : ℕ) : Set.diagonal St ⊆ Rely N k := by
  rintro ⟨x, y⟩ h
  change x = y at h
  subst h
  exact ⟨⟨contract_same rfl rfl rfl rfl, fun h => (h rfl).elim, fun _ _ => rfl,
    fun _ hh _ => hh⟩, id⟩

/-- One thread's guarantee is what every other relies on (`guar_implies_rely_inv_cond_lma`). -/
theorem guar_le_rely {j k : ℕ} (hjk : j ≠ k) : Guar N j ⊆ Rely N k := by
  rintro ⟨x, y⟩ (h | ⟨hx, hy, hc, gk₁, gk₂, gh⟩)
  · exact diagonal_le_rely k (show x = y from h.symm)
  have hnx : x.queue.Nodup := hx.2.2.1
  refine ⟨⟨hc k (Ne.symm hjk), fun hne => ?_, fun h hh => ?_, fun h hh hks => ?_⟩, fun _ => hy⟩
  · -- `knows_succ k` is set only by its successor `j`, which stays its successor.
    obtain ⟨hf, -, -, hkj⟩ := gk₂ k (Ne.symm hjk) (fun e => hne e.symm)
    have hkj' := QueueContract.adj_succ (hc k (Ne.symm hjk)).2.2.1 hnx hkj
    exact ⟨hkj'.mem.1, hkj'.not_last hy.2.2.1, hf⟩
  · -- `k`'s predecessor's `knows_succ` is not `j`'s to change.
    by_contra hne
    by_cases hhj : h = j
    · subst hhj
      exact (gk₁ hne).1 hh.mem.1
    · obtain ⟨-, -, -, hhj'⟩ := gk₂ h hhj (fun e => hne e.symm)
      exact hjk (hhj'.unique_right hnx hh)
  · -- A predecessor that does not know of `k` stays: `j` by its guarantee, others by contract.
    by_cases hhj : h = j
    · subst hhj
      exact gh k hh hks
    · exact QueueContract.adj_succ (hc h hhj).2.2.1 hnx hh

/-- The start establishes the invariant, and every thread starts not queued. -/
theorem init_pre (s : St) (hs : s ∈ Init) : ∀ j < N, s ∈ Out j ∩ Invar N := by
  obtain ⟨hq, hp⟩ := hs
  intro j _
  refine ⟨by simp [Out, hq],
    fun k => ⟨by rw [hp]; exact (Option.some_ne_none k).symm, fun hk => ?_⟩,
    fun l hl => ?_, by simp [hq], by simp [hq]⟩
  · rw [hq] at hk; exact absurd hk List.not_mem_nil
  · change s.queue.getLast? = some l at hl
    simp [hq] at hl

/-- **The intermediate MCS lock** (`mcs0_global`): `N` threads, each acquiring and releasing
forever, from the start, with nothing else running, keep to their guarantees; none ever ends. -/
theorem mcs0 (hN : 0 < N) :
    Comp.RGPTriple (Set.diagonal St) Set.univ Init (Comp.parN worker N : Comp C Unit)
      fun _ => ∅ := by
  have h := Comp.RGPTriple.parN (N := N) (m := worker (C := C)) (R := fun i => relRTC (Rely N i))
    (G := Guar N) (P := fun i => Out i ∩ Invar N) (Q := fun _ => ∅) (fun i hi => worker_rg hi)
    (fun i _ => (diagonal_le_rely i).trans (subset_relRTC _))
    (fun j _ k _ hjk => (guar_le_rely hjk).trans (subset_relRTC _)) N le_rfl
  refine Comp.STriple.conseq (fun s hs => init_pre s hs) (fun _ => rgp_mono ?_)
    (h.mono_rg (fun x hx => Or.inl hx) (Set.subset_univ _))
  rintro _ h
  exact h 0 hN

end V0



/-! ## The concrete version (`MCS_2`)

Each thread owns a node on the heap, with its flag and a pointer to its successor's node; the
tail points to the last node. Acquiring swaps the own node in as the tail, and points the
predecessor's node at it. Releasing reads the successor's pointer; if there is none, a
compare-and-swap on the tail empties the queue, and if that fails, a successor is joining, so it
reads the pointer until it is set; then it frees the successor's flag. The queue of threads and
the outcome of the compare-and-swap are ghost state. -/

namespace V2

/-- A node: whether its owner waits, and its successor's node (`next_node`). -/
structure Node where
  wait : Bool
  next : Option ℕ

/-- The state (`mcs2_state`): pointers are addresses, `none` the null pointer; a thread's own
node is never null, so `myptr` is an address. -/
structure St where
  heap : ℕ → Node
  tail : Option ℕ
  prev : ℕ → Option ℕ
  succ : ℕ → Option ℕ
  myptr : ℕ → ℕ
  queue : List ℕ
  casResult : ℕ → Bool

/-- Thread `i`'s node. -/
abbrev St.mynode (s : St) (i : ℕ) : Node := s.heap (s.myptr i)

variable (N : ℕ)

/-- The start (`mcs2_init`). -/
def Init : Set St :=
  {s | s.queue = [] ∧ s.tail = none ∧ (∀ i, s.prev i = none) ∧ ∀ i, s.myptr i = i}

/-- Inherited from the intermediate version (`mcs2_inv_prev`). -/
def InvPrev : Set St :=
  {s | ∀ i ∈ s.queue, (s.prev i = none → AtHead i s.queue) ∧
    (s.prev i ≠ none → ((s.mynode i).wait = true ↔ ¬AtHead i s.queue)) ∧
    ∀ h, Adj h i s.queue → s.prev i = some (s.myptr h)}

/-- The last node has no successor (`mcs2_inv_last`). -/
def InvLast : Set St := {s | ∀ l, s.queue.getLast? = some l → (s.mynode l).next = none}

/-- The queue is of distinct threads (`mcs2_inv_queue`). -/
def InvQueue : Set St := {s | s.queue.Nodup ∧ ∀ i ∈ s.queue, i < N}

/-- The tail is the last thread's node (`mcs2_inv_tail`). -/
def InvTail : Set St := {s | s.tail = s.queue.getLast?.map s.myptr}

/-- A queued node points to nothing or to its successor's (`mcs2_inv_next`). -/
def InvNext : Set St :=
  {s | ∀ i ∈ s.queue, (s.mynode i).next = none ∨
    ∃ j, (s.mynode i).next = some (s.myptr j) ∧ Adj i j s.queue}

/-- Threads own different nodes (`mcs2_inv_ptr`). -/
def InvPtr : Set St := {s | Function.Injective s.myptr}

/-- The invariant (`mcs2_invar`). -/
def Invar : Set St :=
  {s | s ∈ InvPrev ∧ s ∈ InvLast ∧ s ∈ InvQueue N ∧ s ∈ InvTail ∧ s ∈ InvNext ∧ s ∈ InvPtr}

/-- A thread's flag is freed only by its predecessor leaving (`mcs2_contract_wait`). -/
def WaitContract (i : ℕ) (p : St × St) : Prop :=
  (p.1.mynode i).wait ≠ (p.2.mynode i).wait → i ∈ p.1.queue ∧ ¬AtHead i p.1.queue ∧
    AtHead i p.2.queue ∧ (p.1.mynode i).wait = true ∧ (p.2.mynode i).wait = false

/-- What the others promise thread `i` (`mcs2_contract_locals_id`, `mcs2_contract_queue`,
`mcs2_contract_wait`): its pointers, and everyone's own node, are left alone. -/
def Contract (i : ℕ) : Set (St × St) :=
  {p | p.2.prev i = p.1.prev i ∧ p.2.succ i = p.1.succ i ∧ p.2.casResult i = p.1.casResult i ∧
    p.2.myptr = p.1.myptr ∧ QueueContract i p.1.queue p.2.queue ∧ WaitContract i p}

/-- Thread `i`'s rely (`mcs2_rely`). -/
def RelyRaw (i : ℕ) : Set (St × St) :=
  {p | p ∈ Contract i ∧
    ((p.2.mynode i).next ≠ (p.1.mynode i).next →
      i ∈ p.2.queue ∧ p.2.queue.getLast? ≠ some i ∧ (p.1.mynode i).next = none) ∧
    (∀ h, Adj h i p.1.queue → (p.1.mynode h).next = (p.2.mynode h).next) ∧
    (∀ h, Adj h i p.1.queue → (p.1.mynode h).next = none → Adj h i p.2.queue)}

/-- Thread `i`'s guarantee (`mcs2_guar`). -/
def GuarRaw (i : ℕ) : Set (St × St) :=
  {p | (∀ j, j ≠ i → p ∈ Contract j) ∧
    ((p.1.mynode i).next ≠ (p.2.mynode i).next → i ∉ p.1.queue ∧ (p.2.mynode i).next = none) ∧
    (∀ h, h ≠ i → (p.1.mynode h).next ≠ (p.2.mynode h).next →
      (p.1.mynode h).next = none ∧ (p.2.mynode h).next ≠ none ∧
        p.1.prev i = some (p.1.myptr h) ∧ Adj h i p.1.queue) ∧
    (∀ j, Adj i j p.1.queue → (p.1.mynode i).next = none → Adj i j p.2.queue)}

/-- The rely, keeping the invariant. -/
def Rely (i : ℕ) : Set (St × St) := {p | p ∈ RelyRaw i ∧ (p.1 ∈ Invar N → p.2 ∈ Invar N)}

/-- The guarantee, between states of the invariant. -/
def Guar (i : ℕ) : Set (St × St) :=
  {p | p.2 = p.1 ∨ p.1 ∈ Invar N ∧ p.2 ∈ Invar N ∧ p ∈ GuarRaw i}

theorem diagonal_le_guar (i : ℕ) : Set.diagonal St ⊆ Guar N i := fun _ h => Or.inl h.symm

/-! ### The program -/

/-- Write the node at an address. -/
def setNode (a : ℕ) (f : Node → Node) (s : St) : St :=
  { s with heap := Function.update s.heap a (f (s.heap a)) }

/-- `myptr@i→wait := True` -/
def markWaiting (i : ℕ) (s : St) : St := setNode (s.myptr i) (fun n => { n with wait := true }) s

/-- `myptr@i→next_node := Null` -/
def clearNext (i : ℕ) (s : St) : St := setNode (s.myptr i) (fun n => { n with next := none }) s

/-- `⟨ prev[i] := tail ; tail := myptr i ⟩`, the ghost queue gaining `i` (`mcs2_swap`). -/
def swap (i : ℕ) (s : St) : St :=
  { s with prev := Function.update s.prev i s.tail, tail := some (s.myptr i),
           queue := s.queue ++ [i] }

/-- `prev@i→next_node := myptr i` -/
def linkPrev (i : ℕ) (s : St) : St :=
  match s.prev i with
  | some a => setNode a (fun n => { n with next := some (s.myptr i) }) s
  | none => s

/-- `succ[i] := next_node (heap (myptr i))` -/
def readNext (i : ℕ) (s : St) : St :=
  { s with succ := Function.update s.succ i (s.mynode i).next }

/-- `aux_cas_result := False` -/
def clearCas (i : ℕ) (s : St) : St := { s with casResult := Function.update s.casResult i false }

/-- The compare-and-swap on the tail (`mcs2_cas`). -/
def cas (i : ℕ) (s : St) : St :=
  if s.tail = some (s.myptr i) then
    { s with tail := none, casResult := Function.update s.casResult i true, queue := [] }
  else { s with casResult := Function.update s.casResult i false }

/-- Free the successor's flag; the ghost queue loses its head (`mcs2_update_flag`). -/
def freeSucc (i : ℕ) (s : St) : St :=
  match s.succ i with
  | some a => { setNode a (fun n => { n with wait := false }) s with queue := s.queue.tail }
  | none => { s with queue := s.queue.tail }

section Program

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set St)] [SyncSteps C St]

/-- Acquire (`mcs2_acq`). -/
noncomputable def acquire (i : ℕ) : Comp C Unit := do
  Comp.update (markWaiting i)
  Comp.update (clearNext i)
  Comp.update (swap i)
  if ← Comp.check fun s => (s.prev i).isSome then
    Comp.update (linkPrev i)
    Comp.spinUntil fun s => !(s.mynode i).wait

/-- With no successor seen, try to empty the queue; failing that, wait for the successor's
pointer (the first `IF` of `mcs2_rel`). -/
noncomputable def casOrWait (i : ℕ) : Comp C Unit := do
  if ← Comp.check fun s => (s.succ i).isNone then
    Comp.update (cas i)
    if ← Comp.check fun s => !s.casResult i then
      Comp.update (readNext i)
      Comp.loopUntil (fun s => (s.succ i).isSome) (Comp.update (readNext i))

/-- Unless the queue was emptied, free the successor (the second `IF` of `mcs2_rel`). -/
noncomputable def freeIfQueued (i : ℕ) : Comp C Unit := do
  if ← Comp.check fun s => !s.casResult i then
    Comp.update (freeSucc i)

/-- Release (`mcs2_rel`). -/
noncomputable def release (i : ℕ) : Comp C Unit := do
  Comp.update (readNext i)
  Comp.update (clearCas i)
  casOrWait i
  freeIfQueued i

/-- A thread: acquire and release, forever. -/
noncomputable def worker (i : ℕ) : Comp C Unit := do
  repeat
    acquire i
    release i

end Program

/-! ### The assertions between steps -/

/-- Not queued. -/
def Out (i : ℕ) : Set St := {s | i ∉ s.queue}

/-- Not queued, waiting. -/
def B1 (i : ℕ) : Set St := {s | i ∉ s.queue ∧ (s.mynode i).wait = true}

/-- Not queued, waiting, with no successor (`pre_swap`). -/
def PreSwap (i : ℕ) : Set St :=
  {s | i ∉ s.queue ∧ (s.mynode i).wait = true ∧ (s.mynode i).next = none}

/-- Queued and waiting, the predecessor's node not yet pointing here (`post_swap`). -/
def PostSwap (i : ℕ) : Set St :=
  {s | i ∈ s.queue ∧ (s.mynode i).wait = true ∧
    ∀ h, Adj h i s.queue → (s.mynode h).next = none}

/-- Queued, the predecessor's node pointing on (`pre_acq_loop`). -/
def PreLoop (i : ℕ) : Set St :=
  {s | i ∈ s.queue ∧ (∀ h, Adj h i s.queue → (s.mynode h).next ≠ none) ∧ s.prev i ≠ none}

/-- Holding the lock: at the head. -/
def Held (i : ℕ) : Set St := {s | AtHead i s.queue}

/-- The successor read is nothing or the next thread's node (`succ_null_or_some`). -/
def SuccOk (s : St) (i : ℕ) : Prop :=
  s.succ i = none ∨ ∀ j, s.succ i = some (s.myptr j) → Adj i j s.queue

/-- The successor read, if any, is the own node's pointer (`succ_next_link`). -/
def SuccLink (s : St) (i : ℕ) : Prop := s.succ i ≠ none → s.succ i = (s.mynode i).next

/-- The successor is known (`knows_succ`). -/
def Knows (s : St) (i : ℕ) : Prop := s.succ i ≠ none ∧ s.succ i = (s.mynode i).next

/-- After reading the successor (`midpoint_rel_1`). -/
def M1 (i : ℕ) : Set St := {s | AtHead i s.queue ∧ SuccOk s i ∧ SuccLink s i}

/-- And clearing the ghost result (`midpoint_rel_2`). -/
def M2 (i : ℕ) : Set St :=
  {s | AtHead i s.queue ∧ SuccOk s i ∧ SuccLink s i ∧ s.casResult i = false}

/-- After the compare-and-swap (`midpoint_rel_4`). -/
def M4 (i : ℕ) : Set St :=
  {s | (s.casResult i = true → i ∉ s.queue) ∧
    (s.casResult i = false → AtHead i s.queue ∧ ∃ j, Adj i j s.queue) ∧
    SuccOk s i ∧ SuccLink s i ∧ s.succ i = none}

/-- The compare-and-swap failed: a successor is joining (`midpoint_rel_5`). -/
def M5 (i : ℕ) : Set St :=
  {s | s.casResult i = false ∧ AtHead i s.queue ∧ (∃ j, Adj i j s.queue) ∧ SuccLink s i ∧
    s.succ i = none}

/-- Reading the successor until it is there (`midpoint_rel_6`). -/
def M6 (i : ℕ) : Set St :=
  {s | s.casResult i = false ∧ AtHead i s.queue ∧ (∃ j, Adj i j s.queue) ∧ SuccLink s i ∧
    SuccOk s i}

/-- Knowing the successor (`midpoint_rel_9`). -/
def M9 (i : ℕ) : Set St := {s | s.casResult i = false ∧ AtHead i s.queue ∧ Knows s i}

/-- Before the last block (`pre_last_block`). -/
def M11 (i : ℕ) : Set St :=
  {s | (s.casResult i = true → i ∉ s.queue) ∧
    (s.casResult i = false → AtHead i s.queue ∧ Knows s i)}

/-! ### What the rely keeps -/

variable {N} {i : ℕ}

theorem stable_of {P : Set St}
    (h : ∀ x y, (x, y) ∈ RelyRaw i → x ∈ Invar N → y ∈ Invar N → x ∈ P → y ∈ P) :
    Stable (P ∩ Invar N) (Rely N i) :=
  fun ⟨x, y⟩ ⟨hr, hI⟩ ⟨hx, hxI⟩ => ⟨h x y hr hxI (hI hxI) hx, hI hxI⟩

/-- A test of the thread's own variables keeps what the rely keeps. -/
theorem stable_test {P : Set St} {c : St → Bool} (hP : Stable (P ∩ Invar N) (Rely N i))
    (hc : ∀ x y, (x, y) ∈ RelyRaw i → c y = c x) (b : Bool) :
    Stable (P ∩ {s | c s = b} ∩ Invar N) (Rely N i) := by
  rintro ⟨x, y⟩ hr ⟨⟨hx, hb⟩, hxI⟩
  obtain ⟨hy, hyI⟩ := hP _ hr ⟨hx, hxI⟩
  exact ⟨⟨hy, by change c y = b; rw [hc x y hr.1]; exact hb⟩, hyI⟩

section Kept

variable {x y : St} (hr : (x, y) ∈ RelyRaw i)
include hr

theorem kept_out (h : i ∉ x.queue) : i ∉ y.queue := fun h' => h (hr.1.2.2.2.2.1.1.mpr h')

theorem kept_in (h : i ∈ x.queue) : i ∈ y.queue := hr.1.2.2.2.2.1.1.mp h

theorem kept_head (h : AtHead i x.queue) : AtHead i y.queue :=
  QueueContract.atHead hr.1.2.2.2.2.1 h

theorem kept_succ_adj (hx : x.queue.Nodup) {j : ℕ} (h : Adj i j x.queue) : Adj i j y.queue :=
  QueueContract.adj_succ hr.1.2.2.2.2.1 hx h

theorem kept_wait_out (h : i ∉ x.queue) : (y.mynode i).wait = (x.mynode i).wait := by
  by_contra hne
  exact h (hr.1.2.2.2.2.2 (fun e => hne e.symm)).1

theorem kept_next_out (h : i ∉ y.queue) : (y.mynode i).next = (x.mynode i).next := by
  by_contra hne
  exact h (hr.2.1 hne).1

theorem kept_succOk (hx : x.queue.Nodup) (h : SuccOk x i) : SuccOk y i := by
  rcases h with h | h
  · left; rw [hr.1.2.1]; exact h
  · right
    intro j hj
    rw [hr.1.2.1, hr.1.2.2.2.1] at hj
    exact kept_succ_adj hr hx (h j hj)

theorem kept_succLink (h : SuccLink x i) : SuccLink y i := by
  intro hn
  rw [hr.1.2.1] at hn ⊢
  rw [h hn]
  by_contra hne
  have := (hr.2.1 (fun e => hne e.symm)).2.2
  exact hn (by rw [h hn, this])

theorem kept_knows (h : Knows x i) : Knows y i :=
  ⟨by rw [hr.1.2.1]; exact h.1, kept_succLink hr (fun _ => h.2) (by rw [hr.1.2.1]; exact h.1)⟩

end Kept

theorem stable_out : Stable (Out i ∩ Invar N) (Rely N i) :=
  stable_of fun _ _ hr _ _ h => kept_out hr h

theorem stable_b1 : Stable (B1 i ∩ Invar N) (Rely N i) :=
  stable_of fun _ _ hr _ _ ⟨h, hw⟩ => ⟨kept_out hr h, by rw [kept_wait_out hr h]; exact hw⟩

theorem stable_preSwap : Stable (PreSwap i ∩ Invar N) (Rely N i) :=
  stable_of fun _ _ hr _ _ ⟨h, hw, hn⟩ => ⟨kept_out hr h, by rw [kept_wait_out hr h]; exact hw,
    by rw [kept_next_out hr (kept_out hr h)]; exact hn⟩

/-- Queued and waiting, the predecessor's node not yet pointing here (`mcs2_stable_post_swap`):
the predecessor does not leave before pointing here, so the thread is not freed. -/
theorem stable_postSwap : Stable (PostSwap i ∩ Invar N) (Rely N i) :=
  stable_of fun x y hr _ hy ⟨hin, hw, hks⟩ => by
    obtain ⟨⟨_, _, _, _, hq, hwc⟩, _, hpr, hhd⟩ := hr
    have hny : y.queue.Nodup := hy.2.2.1.1
    refine ⟨hq.1.mp hin, ?_, fun h hh => ?_⟩
    · by_contra hc
      have hch := hwc (by rw [hw]; exact fun e => hc e.symm)
      obtain ⟨h, hh⟩ := exists_adj_of_not_atHead hin hch.2.1
      exact (hhd h hh (hks h hh)).not_atHead hny hch.2.2.1
    · have hx := QueueContract.adj_pred hq hny hh
      rw [← hpr h hx]
      exact hks h hx

theorem stable_postSwap_test (b : Bool) :
    Stable (PostSwap i ∩ {s | (s.prev i).isSome = b} ∩ Invar N) (Rely N i) :=
  stable_test stable_postSwap (fun _ _ hr => by rw [hr.1.1]) b

/-- The predecessor's node pointing on (`mcs2_stable_next_of_pred_not_none`). -/
theorem stable_preLoop : Stable (PreLoop i ∩ Invar N) (Rely N i) :=
  stable_of fun x y hr _ hy ⟨hin, hks, hp⟩ => by
    refine ⟨kept_in hr hin, fun h hh => ?_, by rw [hr.1.1]; exact hp⟩
    have hx := QueueContract.adj_pred hr.1.2.2.2.2.1 hy.2.2.1.1 hh
    rw [← hr.2.2.1 h hx]
    exact hks h hx

theorem stable_held : Stable (Held i ∩ Invar N) (Rely N i) :=
  stable_of fun _ _ hr _ _ h => kept_head hr h

theorem stable_m1 : Stable (M1 i ∩ Invar N) (Rely N i) :=
  stable_of fun _ _ hr hx _ ⟨hh, ho, hl⟩ =>
    ⟨kept_head hr hh, kept_succOk hr hx.2.2.1.1 ho, kept_succLink hr hl⟩

theorem stable_m2 : Stable (M2 i ∩ Invar N) (Rely N i) :=
  stable_of fun _ _ hr hx _ ⟨hh, ho, hl, hc⟩ =>
    ⟨kept_head hr hh, kept_succOk hr hx.2.2.1.1 ho, kept_succLink hr hl,
      by rw [hr.1.2.2.1]; exact hc⟩

theorem stable_m2_test (b : Bool) :
    Stable (M2 i ∩ {s | (s.succ i).isNone = b} ∩ Invar N) (Rely N i) :=
  stable_test stable_m2 (fun _ _ hr => by rw [hr.1.2.1]) b

theorem stable_m4 : Stable (M4 i ∩ Invar N) (Rely N i) :=
  stable_of fun x _ hr hx _ ⟨h₁, h₂, ho, hl, hn⟩ => by
    have hc := hr.1.2.2.1
    refine ⟨fun h => kept_out hr (h₁ (by rw [← hc]; exact h)), fun h => ?_,
      kept_succOk hr hx.2.2.1.1 ho, kept_succLink hr hl, by rw [hr.1.2.1]; exact hn⟩
    obtain ⟨hh, j, hj⟩ := h₂ (by rw [← hc]; exact h)
    exact ⟨kept_head hr hh, j, kept_succ_adj hr hx.2.2.1.1 hj⟩

theorem stable_m4_test (b : Bool) :
    Stable (M4 i ∩ {s | (!s.casResult i) = b} ∩ Invar N) (Rely N i) :=
  stable_test stable_m4 (fun _ _ hr => by rw [hr.1.2.2.1]) b

theorem stable_m5 : Stable (M5 i ∩ Invar N) (Rely N i) :=
  stable_of fun _ _ hr hx _ ⟨hc, hh, ⟨j, hj⟩, hl, hn⟩ =>
    ⟨by rw [hr.1.2.2.1]; exact hc, kept_head hr hh, ⟨j, kept_succ_adj hr hx.2.2.1.1 hj⟩,
      kept_succLink hr hl, by rw [hr.1.2.1]; exact hn⟩

theorem stable_m6 : Stable (M6 i ∩ Invar N) (Rely N i) :=
  stable_of fun _ _ hr hx _ ⟨hc, hh, ⟨j, hj⟩, hl, ho⟩ =>
    ⟨by rw [hr.1.2.2.1]; exact hc, kept_head hr hh, ⟨j, kept_succ_adj hr hx.2.2.1.1 hj⟩,
      kept_succLink hr hl, kept_succOk hr hx.2.2.1.1 ho⟩

theorem stable_m9 : Stable (M9 i ∩ Invar N) (Rely N i) :=
  stable_of fun _ _ hr _ _ ⟨hc, hh, hk⟩ =>
    ⟨by rw [hr.1.2.2.1]; exact hc, kept_head hr hh, kept_knows hr hk⟩

theorem stable_m11 : Stable (M11 i ∩ Invar N) (Rely N i) :=
  stable_of fun _ _ hr _ _ ⟨h₁, h₂⟩ => by
    have hc := hr.1.2.2.1
    refine ⟨fun h => kept_out hr (h₁ (by rw [← hc]; exact h)), fun h => ?_⟩
    obtain ⟨hh, hk⟩ := h₂ (by rw [← hc]; exact h)
    exact ⟨kept_head hr hh, kept_knows hr hk⟩

theorem stable_m11_test (b : Bool) :
    Stable (M11 i ∩ {s | (!s.casResult i) = b} ∩ Invar N) (Rely N i) :=
  stable_test stable_m11 (fun _ _ hr => by rw [hr.1.2.2.1]) b

/-! ### Writing a node -/

theorem mynode_setNode_self {s : St} {k : ℕ} {f : Node → Node} :
    (setNode (s.myptr k) f s).mynode k = f (s.mynode k) := by
  simp [setNode, St.mynode]

theorem mynode_setNode_ne {s : St} {k l : ℕ} {f : Node → Node} (hinj : Function.Injective s.myptr)
    (h : l ≠ k) : (setNode (s.myptr k) f s).mynode l = s.mynode l := by
  simp [setNode, St.mynode, Function.update_of_ne (hinj.ne h)]

theorem next_setWait {s : St} {a l : ℕ} {w : Bool} :
    ((setNode a (fun n => { n with wait := w }) s).mynode l).next = (s.mynode l).next := by
  simp only [setNode, St.mynode, Function.update_apply]
  split_ifs with h <;> simp [h]

theorem wait_setNext {s : St} {a l : ℕ} {v : Option ℕ} :
    ((setNode a (fun n => { n with next := v }) s).mynode l).wait = (s.mynode l).wait := by
  simp only [setNode, St.mynode, Function.update_apply]
  split_ifs with h <;> simp [h]

/-- A step that changes none of thread `j`'s variables, nor its node's flag, keeps its contract. -/
theorem contract_same {j : ℕ} {s t : St} (hp : t.prev j = s.prev j) (hs : t.succ j = s.succ j)
    (hc : t.casResult j = s.casResult j) (hm : t.myptr = s.myptr) (hq : t.queue = s.queue)
    (hw : (t.mynode j).wait = (s.mynode j).wait) : (s, t) ∈ Contract j :=
  ⟨hp, hs, hc, hm, by rw [hq]; exact QueueContract.refl _ _, fun h => (h hw.symm).elim⟩

/-! ### Acquire -/

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set St)] [SyncSteps C St]

/-- `myptr@i→wait := True` (`acq_init_1`). -/
theorem acq1 :
    Comp.FTripleS rgpFamily false (relRTC (Rely N i)) (Guar N i) (Out i ∩ Invar N)
      (Comp.update (markWaiting i) : Comp C Unit) (fun _ => true) fun _ => B1 i ∩ Invar N := by
  have hinv : ∀ s ∈ Out i ∩ Invar N, markWaiting i s ∈ Invar N := by
    rintro s ⟨hn, hP, hL, hQ, hT, hN, hPtr⟩
    refine ⟨fun k hk => ?_, fun l hl => ?_, hQ, hT, fun k hk => ?_, hPtr⟩
    · rw [show (markWaiting i s).mynode k = s.mynode k from
        mynode_setNode_ne hPtr (fun e => hn (e ▸ hk))]
      exact hP k hk
    · rw [markWaiting, next_setWait]; exact hL l hl
    · rw [markWaiting, next_setWait]; exact hN k hk
  refine Comp.FTripleS.update (diagonal_le_guar N i) stable_out stable_b1 hinv
    (fun s ⟨hn, _⟩ => ⟨hn, by rw [markWaiting, mynode_setNode_self]⟩)
    fun s hs => Or.inr ⟨hs.2, hinv s hs, ?_⟩
  refine ⟨fun j hj => contract_same rfl rfl rfl rfl rfl ?_, fun h => ?_, fun h _ hne => ?_,
    fun _ hj _ => hj⟩
  · rw [markWaiting, mynode_setNode_ne hs.2.2.2.2.2.2 hj]
  · exact (h (by rw [markWaiting, next_setWait])).elim
  · exact (hne (by rw [markWaiting, next_setWait])).elim

/-- `myptr@i→next_node := Null` (`acq_init_2`). -/
theorem acq2 :
    Comp.FTripleS rgpFamily false (relRTC (Rely N i)) (Guar N i) (B1 i ∩ Invar N)
      (Comp.update (clearNext i) : Comp C Unit) (fun _ => true) fun _ => PreSwap i ∩ Invar N := by
  have hinv : ∀ s ∈ B1 i ∩ Invar N, clearNext i s ∈ Invar N := by
    rintro s ⟨⟨hn, _⟩, hP, hL, hQ, hT, hN, hPtr⟩
    refine ⟨fun k hk => ?_, fun l hl => ?_, hQ, hT, fun k hk => ?_, hPtr⟩
    · have := hP k hk
      simp only [clearNext, wait_setNext] at this ⊢
      exact this
    · rw [show (clearNext i s).mynode l = s.mynode l from mynode_setNode_ne hPtr
        (fun e => hn (e ▸ List.mem_of_getLast? hl))]
      exact hL l hl
    · rw [show (clearNext i s).mynode k = s.mynode k from
        mynode_setNode_ne hPtr (fun e => hn (e ▸ hk))]
      exact hN k hk
  refine Comp.FTripleS.update (diagonal_le_guar N i) stable_b1 stable_preSwap hinv
    (fun s ⟨⟨hn, hw⟩, _⟩ => ⟨hn, by rw [clearNext, wait_setNext]; exact hw,
      by rw [clearNext, mynode_setNode_self]⟩)
    fun s hs => Or.inr ⟨hs.2, hinv s hs, ?_⟩
  have hPtr := hs.2.2.2.2.2.2
  refine ⟨fun j _ => contract_same rfl rfl rfl rfl rfl (by rw [clearNext, wait_setNext]),
    fun _ => ⟨hs.1.1, by rw [clearNext, mynode_setNode_self]⟩, fun h hh hne => ?_,
    fun j hj => absurd hj.mem.1 hs.1.1⟩
  exact (hne (by rw [clearNext, mynode_setNode_ne hPtr hh])).elim

/-- Joining the queue (`acq_swap`): the old tail is the predecessor's node. -/
theorem acq3 (hi : i < N) :
    Comp.FTripleS rgpFamily false (relRTC (Rely N i)) (Guar N i) (PreSwap i ∩ Invar N)
      (Comp.update (swap i) : Comp C Unit) (fun _ => true) fun _ => PostSwap i ∩ Invar N := by
  have hinv : ∀ s ∈ PreSwap i ∩ Invar N, swap i s ∈ Invar N := by
    rintro s ⟨⟨hn, hw, hnx⟩, hP, hL, ⟨hnd, hlt⟩, hT, hN, hPtr⟩
    refine ⟨fun k hk => ?_, fun l hl => ?_, ⟨?_, ?_⟩, ?_, fun k hk => ?_, hPtr⟩
    · change k ∈ s.queue ++ [i] at hk
      change (Function.update s.prev i s.tail k = none → AtHead k (s.queue ++ [i])) ∧
        (Function.update s.prev i s.tail k ≠ none →
          ((s.mynode k).wait = true ↔ ¬AtHead k (s.queue ++ [i]))) ∧
        ∀ h, Adj h k (s.queue ++ [i]) → Function.update s.prev i s.tail k = some (s.myptr h)
      by_cases hki : k = i
      · subst hki
        rw [Function.update_self, hT]
        refine ⟨fun he => ?_, fun hne => ?_, fun h hh => ?_⟩
        · rw [List.getLast?_eq_none_iff.mp (Option.map_eq_none_iff.mp he)]; rfl
        · have hq : s.queue ≠ [] := fun e => hne (by rw [e]; rfl)
          rw [hw, V0.atHead_append hq]
          simp only [true_iff]
          intro hh
          obtain ⟨u, hu⟩ := atHead_iff.mp hh
          exact hn (by rw [hu]; simp)
        · rcases adj_append hh with hh | ⟨hl, -⟩
          · exact absurd hh.mem.2 hn
          · rw [hl]; rfl
      · have hkq : k ∈ s.queue := by simpa [hki] using hk
        have hne : s.queue ≠ [] := List.ne_nil_of_mem hkq
        rw [Function.update_of_ne hki, V0.atHead_append hne]
        obtain ⟨h₁, h₂, h₃⟩ := hP k hkq
        refine ⟨h₁, h₂, fun h hh => ?_⟩
        rcases adj_append hh with hh | ⟨-, rfl⟩
        · exact h₃ h hh
        · exact absurd rfl hki
    · change (s.queue ++ [i]).getLast? = some l at hl
      rw [List.getLast?_append, List.getLast?_singleton, Option.some_or] at hl
      obtain rfl := Option.some_inj.mp hl
      exact hnx
    · change (s.queue ++ [i]).Nodup
      rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton _,
        by simpa using fun (a : ℕ) (ha : a ∈ s.queue) (e : a = i) => hn (e ▸ ha)⟩
    · intro k hk
      rcases List.mem_append.mp hk with hk | hk
      · exact hlt k hk
      · rw [List.mem_singleton.mp hk]; exact hi
    · change some (s.myptr i) = (s.queue ++ [i]).getLast?.map s.myptr
      simp
    · change k ∈ s.queue ++ [i] at hk
      change (s.mynode k).next = none ∨
        ∃ j, (s.mynode k).next = some (s.myptr j) ∧ Adj k j (s.queue ++ [i])
      rcases List.mem_append.mp hk with hk | hk
      · rcases hN k hk with h | ⟨j, hj, hadj⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, hj, hadj.append⟩
      · rw [List.mem_singleton.mp hk]; exact Or.inl hnx
  refine Comp.FTripleS.update (diagonal_le_guar N i) stable_preSwap stable_postSwap hinv ?_
    fun s hs => Or.inr ⟨hs.2, hinv s hs, ?_⟩
  · rintro s ⟨⟨hn, hw, _⟩, _, hL, _⟩
    refine ⟨List.mem_append_right _ (List.mem_singleton_self _), hw, fun h hh => ?_⟩
    rcases adj_append hh with hh | ⟨hl, -⟩
    · exact absurd hh.mem.2 hn
    · exact hL h hl
  · obtain ⟨⟨hn, _, _⟩, _⟩ := hs
    exact ⟨fun j hj => ⟨Function.update_of_ne hj _ _, rfl, rfl, rfl, QueueContract.enq hj,
      fun h => (h rfl).elim⟩, fun h => (h rfl).elim, fun _ _ hne => (hne rfl).elim,
      fun j hj => absurd hj.mem.1 hn⟩

theorem linkPrev_of {s : St} {a : ℕ} (hp : s.prev i = some a) :
    linkPrev i s = setNode a (fun n => { n with next := some (s.myptr i) }) s := by
  simp [linkPrev, hp]

/-- A queued thread that recorded a predecessor and still waits has it. -/
theorem adj_prev {s : St} (hs : s ∈ PostSwap i ∩ Invar N) {a : ℕ} (hp : s.prev i = some a) :
    ∃ h, a = s.myptr h ∧ Adj h i s.queue := by
  obtain ⟨⟨hin, hw, _⟩, hP, _⟩ := hs
  obtain ⟨-, h₂, h₃⟩ := hP i hin
  have hnh : ¬AtHead i s.queue := (h₂ (by rw [hp]; exact Option.some_ne_none _)).mp hw
  obtain ⟨h, hh⟩ := exists_adj_of_not_atHead hin hnh
  rw [h₃ h hh] at hp
  exact ⟨h, (Option.some_inj.mp hp).symm, hh⟩

/-- Pointing the predecessor's node here (`acq_if_1`). -/
theorem acq4 :
    Comp.FTripleS rgpFamily false (relRTC (Rely N i)) (Guar N i)
      (PostSwap i ∩ {s | (s.prev i).isSome = true} ∩ Invar N)
          (Comp.update (linkPrev i) : Comp C Unit)
      (fun _ => true) fun _ => PreLoop i ∩ Invar N := by
  have key : ∀ s ∈ PostSwap i ∩ {s | (s.prev i).isSome = true} ∩ Invar N,
      ∃ h, s.prev i = some (s.myptr h) ∧ Adj h i s.queue := fun s ⟨⟨ha, hb⟩, hI⟩ => by
    obtain ⟨a, hp⟩ := Option.isSome_iff_exists.mp hb
    obtain ⟨h, rfl, hh⟩ := adj_prev ⟨ha, hI⟩ hp
    exact ⟨h, hp, hh⟩
  have hinv : ∀ s ∈ PostSwap i ∩ {s | (s.prev i).isSome = true} ∩ Invar N,
      linkPrev i s ∈ Invar N := by
    intro s hs
    obtain ⟨h, hp, hh⟩ := key s hs
    obtain ⟨_, hP, hL, hQ, hT, hN, hPtr⟩ := hs
    rw [linkPrev_of hp]
    refine ⟨fun k hk => ?_, fun l hl => ?_, hQ, hT, fun k hk => ?_, hPtr⟩
    · have := hP k hk
      simp only [wait_setNext] at this ⊢
      exact this
    · rw [show (setNode (s.myptr h) _ s).mynode l = s.mynode l from mynode_setNode_ne hPtr
        (by rintro rfl; exact hh.not_last hQ.1 hl)]
      exact hL l hl
    · by_cases hkh : k = h
      · subst hkh
        exact Or.inr ⟨i, by rw [mynode_setNode_self]; rfl, hh⟩
      · rw [show (setNode (s.myptr h) _ s).mynode k = s.mynode k from mynode_setNode_ne hPtr hkh]
        exact hN k hk
  refine Comp.FTripleS.update (diagonal_le_guar N i)
      (stable_postSwap_test true) stable_preLoop hinv ?_
    fun s hs => Or.inr ⟨hs.2, hinv s hs, ?_⟩
  · intro s hs
    obtain ⟨h, hp, hh⟩ := key s hs
    obtain ⟨⟨⟨hin, _, _⟩, _⟩, _, _, hQ, _, _, hPtr⟩ := hs
    rw [linkPrev_of hp]
    refine ⟨hin, fun h' hh' => ?_, by
      change s.prev i ≠ none; rw [hp]; exact Option.some_ne_none _⟩
    rw [hh'.unique_left hQ.1 hh, mynode_setNode_self]
    exact Option.some_ne_none _
  · obtain ⟨h, hp, hh⟩ := key s hs
    obtain ⟨⟨⟨hin, _, hks⟩, _⟩, _, _, hQ, _, _, hPtr⟩ := hs
    have hhi : h ≠ i := hh.ne hQ.1
    rw [linkPrev_of hp]
    refine ⟨fun j _ => contract_same rfl rfl rfl rfl rfl (by rw [wait_setNext]),
      fun hne => (hne (by rw [mynode_setNode_ne hPtr (Ne.symm hhi)])).elim,
      fun h' _ hne => ?_, fun _ hj _ => hj⟩
    by_cases e : h' = h
    · subst e
      refine ⟨hks h' hh, by rw [mynode_setNode_self]; exact Option.some_ne_none _, hp, hh⟩
    · exact (hne (by rw [mynode_setNode_ne hPtr e])).elim

/-- Spinning until freed (`acq_if_2`): with a predecessor, a thread is freed only at the head. -/
theorem acq5 :
    Comp.RGPTriple (relRTC (Rely N i)) (Guar N i) (PreLoop i ∩ Invar N)
      (Comp.spinUntil (fun s => !(s.mynode i).wait) : Comp C Unit) fun _ => Held i ∩ Invar N :=
  Comp.RGPTriple.spinUntil (diagonal_le_guar N i) stable_preLoop stable_held
      fun s ⟨⟨hin, _, hpn⟩, hP, _⟩ hfree => by
    obtain ⟨-, h₂, -⟩ := hP i hin
    by_contra hh
    have := (h₂ hpn).mpr hh
    simp [this] at hfree

/-- Acquiring, taking a step (`mcs2_acq_overall`). -/
theorem acquire_rgS (hi : i < N) :
    Comp.FTripleS rgpFamily false (relRTC (Rely N i)) (Guar N i) (Out i ∩ Invar N)
      (acquire i : Comp C Unit) (fun _ => true) fun _ => Held i ∩ Invar N := by
  refine Comp.FTripleS.bind acq1 fun _ => (Comp.RGPTriple.of_stepping acq2).bind fun _ =>
    (Comp.RGPTriple.of_stepping (acq3 hi)).bind fun _ =>
      (Comp.RGPTriple.check (diagonal_le_guar N i) stable_postSwap_test).bind fun b => ?_
  cases b
  · exact Comp.RGPTriple.pure_unit fun s ⟨⟨⟨hin, _⟩, hb⟩, hI⟩ => ⟨(hI.1 i hin).1
      (Option.not_isSome_iff_eq_none.mp (by simpa using hb)), hI⟩
  · exact (Comp.RGPTriple.of_stepping acq4).bind fun _ => acq5

/-! ### Release -/

/-- Reading the own node's pointer, from the head: it is nothing or the successor's node. -/
theorem readNext_facts {s : St} (hI : s ∈ Invar N) (hin : i ∈ s.queue) :
    readNext i s ∈ Invar N ∧ SuccOk (readNext i s) i ∧ SuccLink (readNext i s) i ∧
      (s, readNext i s) ∈ Guar N i := by
  have hPtr : Function.Injective s.myptr := hI.2.2.2.2.2
  have hsucc : (readNext i s).succ i = (s.mynode i).next := Function.update_self ..
  refine ⟨hI, ?_, fun _ => hsucc, Or.inr ⟨hI, hI, fun j hj =>
    contract_same rfl (Function.update_of_ne hj _ _) rfl rfl rfl rfl,
    fun h => (h rfl).elim, fun _ _ hne => (hne rfl).elim, fun _ hj _ => hj⟩⟩
  unfold SuccOk
  rw [hsucc]
  rcases hI.2.2.2.2.1 i hin with h | ⟨j, hj, hadj⟩
  · exact Or.inl h
  · exact Or.inr fun j' hj' => by
      rw [hj] at hj'
      rw [← hPtr (Option.some_inj.mp hj')]
      exact hadj

theorem in_of_atHead {xs : List ℕ} (h : AtHead i xs) : i ∈ xs := by
  obtain ⟨t, rfl⟩ := atHead_iff.mp h
  exact List.mem_cons_self ..

/-- `succ[i] := next_node (heap (myptr i))` (`rel_init_1`). -/
theorem rel1 :
    Comp.RGPTriple (relRTC (Rely N i)) (Guar N i) (Held i ∩ Invar N)
      (Comp.update (readNext i) : Comp C Unit) fun _ => M1 i ∩ Invar N := by
  refine Comp.RGPTriple.of_stepping <| Comp.FTripleS.update (diagonal_le_guar N i)
      stable_held stable_m1
    (fun _ ⟨hh, hI⟩ => (readNext_facts hI (in_of_atHead hh)).1)
    (fun _ ⟨hh, hI⟩ => ?_) fun _ ⟨hh, hI⟩ => (readNext_facts hI (in_of_atHead hh)).2.2.2
  obtain ⟨-, ho, hl, -⟩ := readNext_facts hI (in_of_atHead hh)
  exact ⟨hh, ho, hl⟩

/-- `aux_cas_result := False` (`rel_init_2`). -/
theorem rel2 :
    Comp.RGPTriple (relRTC (Rely N i)) (Guar N i) (M1 i ∩ Invar N)
      (Comp.update (clearCas i) : Comp C Unit) fun _ => M2 i ∩ Invar N :=
  Comp.RGPTriple.of_stepping <| Comp.FTripleS.update (diagonal_le_guar N i)
      stable_m1 stable_m2 (fun _ h => h.2)
    (fun _ ⟨⟨hh, ho, hl⟩, _⟩ => ⟨hh, ho, hl, Function.update_self ..⟩)
    fun _ hs => Or.inr ⟨hs.2, hs.2, fun _ hj =>
      contract_same rfl rfl (Function.update_of_ne hj _ _) rfl rfl rfl,
      fun h => (h rfl).elim, fun _ _ hne => (hne rfl).elim, fun _ hj _ => hj⟩

/-- The compare-and-swap on the tail (`rel_cas`): it succeeds exactly when the thread is last. -/
theorem rel3 :
    Comp.RGPTriple (relRTC (Rely N i)) (Guar N i)
      (M2 i ∩ {s | (s.succ i).isNone = true} ∩ Invar N) (Comp.update (cas i) : Comp C Unit)
      fun _ => M4 i ∩ Invar N := by
  -- The tail is the own node exactly when the thread is last.
  have hlast : ∀ s ∈ Invar N, s.tail = some (s.myptr i) ↔ s.queue.getLast? = some i := by
    intro s hI
    rw [hI.2.2.2.1]
    constructor
    · intro h
      obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp h
      rw [hl, hI.2.2.2.2.2 he]
    · intro h; rw [h]; rfl
  have hinv : ∀ s ∈ M2 i ∩ {s | (s.succ i).isNone = true} ∩ Invar N, cas i s ∈ Invar N := by
    rintro s ⟨_, hI⟩
    unfold cas
    split_ifs
    · exact ⟨fun k hk => absurd hk List.not_mem_nil, fun l hl => by simp at hl,
        ⟨List.nodup_nil, fun k hk => absurd hk List.not_mem_nil⟩, rfl,
        fun k hk => absurd hk List.not_mem_nil, hI.2.2.2.2.2⟩
    · exact hI
  refine Comp.RGPTriple.of_stepping <| Comp.FTripleS.update (diagonal_le_guar N i)
      (stable_m2_test true) stable_m4 hinv ?_ ?_
  · rintro s ⟨⟨⟨hh, ho, hl, hc⟩, hn⟩, hI⟩
    have hn' : s.succ i = none := by simpa using hn
    unfold cas
    split_ifs with ht
    · exact ⟨fun _ => List.not_mem_nil, fun h => by simp at h, Or.inl hn',
        fun h => (h hn').elim, hn'⟩
    · refine ⟨fun h => by simp at h, fun _ => ⟨hh, ?_⟩, ho, hl, hn'⟩
      exact exists_adj_of_not_last (in_of_atHead hh) (fun h => ht ((hlast s hI).mpr h))
  · intro s hs
    obtain ⟨⟨⟨hh, -, -, -⟩, -⟩, hI⟩ := id hs
    by_cases ht : s.tail = some (s.myptr i)
    · have hq := eq_singleton_of_last hI.2.2.1.1 hh ((hlast s hI).mp ht)
      refine Or.inr ⟨hI, hinv s hs, ?_⟩
      simp only [cas, ht, ↓reduceIte]
      refine ⟨fun j hj => ⟨rfl, rfl, Function.update_of_ne hj _ _, rfl, ?_,
        fun h => (h rfl).elim⟩, fun h => (h rfl).elim, fun _ _ hne => (hne rfl).elim,
        fun j hj _ => ?_⟩
      · rw [hq]
        exact ⟨by simp [hj], fun _ h => absurd h List.not_mem_nil⟩
      · rw [hq] at hj
        rcases hj with ⟨-, h⟩ | h
        · simp at h
        · exact h.elim
    · simp only [cas, ht, ↓reduceIte]
      exact Or.inr ⟨hI, hI, fun j hj =>
        contract_same rfl rfl (Function.update_of_ne hj _ _) rfl rfl rfl,
        fun h => (h rfl).elim, fun _ _ hne => (hne rfl).elim, fun _ hj _ => hj⟩

/-- Reading the pointer after the compare-and-swap failed (`rel_loop_body`). -/
theorem rel4 :
    Comp.RGPTriple (relRTC (Rely N i)) (Guar N i) (M5 i ∩ Invar N)
      (Comp.update (readNext i) : Comp C Unit) fun _ => M6 i ∩ Invar N :=
  Comp.RGPTriple.of_stepping <| Comp.FTripleS.update (diagonal_le_guar N i) stable_m5 stable_m6
    (fun _ ⟨⟨_, hh, _⟩, hI⟩ => (readNext_facts hI (in_of_atHead hh)).1)
    (fun _ ⟨⟨hc, hh, hs, _, _⟩, hI⟩ =>
      ⟨hc, hh, hs, (readNext_facts hI (in_of_atHead hh)).2.2.1,
        (readNext_facts hI (in_of_atHead hh)).2.1⟩)
    fun _ ⟨⟨_, hh, _⟩, hI⟩ => (readNext_facts hI (in_of_atHead hh)).2.2.2

/-- Reading the pointer until it is set (`rel_loop`): the successor joining sets it. -/
theorem rel5 :
    Comp.RGPTriple (relRTC (Rely N i)) (Guar N i) (M6 i ∩ Invar N)
      (Comp.loopUntil (fun s => (s.succ i).isSome) (Comp.update (readNext i)) : Comp C Unit)
      fun _ => M9 i ∩ Invar N := by
  refine Comp.RGPTriple.loopUntil (diagonal_le_guar N i) stable_m6 stable_m9 ?_ ?_
  · rintro s ⟨⟨hc, hh, _, hl, _⟩, _⟩ hb
    have hn : s.succ i ≠ none := fun e => by simp [e] at hb
    exact ⟨hc, hh, hn, hl hn⟩
  · exact Comp.RGPTriple.of_stepping <| Comp.FTripleS.update (diagonal_le_guar N i) stable_m6
      stable_m6 (fun _ ⟨⟨_, hh, _⟩, hI⟩ => (readNext_facts hI (in_of_atHead hh)).1)
      (fun _ ⟨⟨hc, hh, hs, _, _⟩, hI⟩ =>
        ⟨hc, hh, hs, (readNext_facts hI (in_of_atHead hh)).2.2.1,
          (readNext_facts hI (in_of_atHead hh)).2.1⟩)
      fun _ ⟨⟨_, hh, _⟩, hI⟩ => (readNext_facts hI (in_of_atHead hh)).2.2.2

/-- The first block of release: after it, the queue is emptied, or the successor known. -/
theorem casOrWait_rg :
    Comp.RGPTriple (relRTC (Rely N i)) (Guar N i) (M2 i ∩ Invar N)
      (casOrWait i : Comp C Unit) fun _ => M11 i ∩ Invar N := by
  refine (Comp.RGPTriple.check (diagonal_le_guar N i) stable_m2_test).bind fun b => ?_
  cases b
  · refine Comp.RGPTriple.pure_unit
        fun s ⟨⟨⟨hh, _, hl, hc⟩, hb⟩, hI⟩ => ⟨⟨fun h => ?_, fun _ => ⟨hh, ?_⟩⟩, hI⟩
    · rw [hc] at h; exact Bool.noConfusion h
    · have hn : s.succ i ≠ none := fun e => by simp [e] at hb
      exact ⟨hn, hl hn⟩
  · refine rel3.bind fun _ =>
        (Comp.RGPTriple.check (diagonal_le_guar N i) stable_m4_test).bind fun b => ?_
    cases b
    · exact Comp.RGPTriple.pure_unit fun s ⟨⟨⟨h₁, _⟩, hb⟩, hI⟩ =>
        ⟨⟨fun h => h₁ h, fun h => by simp [h] at hb⟩, hI⟩
    · refine Comp.STriple.conseq (p := M5 i ∩ Invar N) ?_ (fun _ => le_rfl)
        (rel4.bind fun _ => Comp.STriple.conseq subset_rfl (fun _ => rgp_mono ?_) rel5)
      · rintro s ⟨⟨⟨_, h₂, _, hl, hn⟩, hb⟩, hI⟩
        have hc : s.casResult i = false := by simpa using hb
        obtain ⟨hh, hs⟩ := h₂ hc
        exact ⟨⟨hc, hh, hs, hl, hn⟩, hI⟩
      · rintro _ ⟨⟨hc, hh, hk⟩, hI⟩
        exact ⟨⟨fun h => by rw [hc] at h; exact Bool.noConfusion h, fun _ => ⟨hh, hk⟩⟩, hI⟩

theorem freeSucc_of {s : St} {a : ℕ} (hs : s.succ i = some a) :
    freeSucc i s =
      { setNode a (fun n => { n with wait := false }) s with queue := s.queue.tail } := by
  simp [freeSucc, hs]

/-- Every queued thread after the head waits. -/
theorem waits {s : St} (hI : s ∈ Invar N) {k : ℕ} (hk : k ∈ s.queue) (hnh : ¬AtHead k s.queue) :
    (s.mynode k).wait = true ∧ s.prev k ≠ none := by
  obtain ⟨h₁, h₂, -⟩ := hI.1 k hk
  have hpn : s.prev k ≠ none := fun hn => hnh (h₁ hn)
  exact ⟨(h₂ hpn).mpr hnh, hpn⟩

/-- Freeing the successor (`rel_final`): the known successor is the next in the queue. -/
theorem rel6 :
    Comp.RGPTriple (relRTC (Rely N i)) (Guar N i) (M9 i ∩ Invar N)
      (Comp.update (freeSucc i) : Comp C Unit) fun _ => Out i ∩ Invar N := by
  -- The queue is `i :: j :: t`, and the successor read is `j`'s node (`rel_final_succ`).
  have shape : ∀ s ∈ M9 i ∩ Invar N,
      ∃ j t, s.queue = i :: j :: t ∧ s.succ i = some (s.myptr j) := by
    rintro s ⟨⟨-, hh, hn, hl⟩, hI⟩
    rcases hI.2.2.2.2.1 i (in_of_atHead hh) with h | ⟨j, hj, hadj⟩
    · exact absurd (hl.trans h) hn
    obtain ⟨u, hu⟩ := atHead_iff.mp hh
    have := hadj.head_tail hI.2.2.1.1 hh
    rw [hu] at this
    cases u with
    | nil => simp at this
    | cons b t =>
      obtain rfl : b = j := by simpa using this
      exact ⟨b, t, hu, hl.trans hj⟩
  have hinv : ∀ s ∈ M9 i ∩ Invar N, freeSucc i s ∈ Invar N := by
    intro s hs
    obtain ⟨j, t, hq, hsj⟩ := shape s hs
    have hI := hs.2
    obtain ⟨_, hP, hL, ⟨hnd, hlt⟩, hT, hN, hPtr⟩ := hs
    rw [freeSucc_of hsj]
    rw [hq] at hnd hlt
    have hiq : i ∉ j :: t := (List.nodup_cons.mp hnd).1
    have hmn : ∀ k, ((setNode (s.myptr j) (fun n => { n with wait := false }) s).mynode k) =
        if k = j then { s.mynode j with wait := false } else s.mynode k := by
      intro k
      split_ifs with hkj
      · subst hkj; exact mynode_setNode_self
      · exact mynode_setNode_ne hPtr hkj
    refine ⟨fun k hk => ?_, fun l hl => ?_, ⟨?_, ?_⟩, ?_, fun k hk => ?_, hPtr⟩
    · change k ∈ s.queue.tail at hk
      rw [hq] at hk
      change k ∈ j :: t at hk
      have hki : k ≠ i := fun e => hiq (e ▸ hk)
      have hkq : k ∈ s.queue := by rw [hq]; exact List.mem_cons_of_mem _ hk
      have hnh : ¬AtHead k s.queue := by
        rw [hq, atHead_iff]; rintro ⟨_, he⟩; exact hki (List.cons.inj he).1.symm
      obtain ⟨hw, hpn⟩ := waits hI hkq hnh
      obtain ⟨-, -, h₃⟩ := hP k hkq
      change (s.prev k = none → AtHead k s.queue.tail) ∧
        (s.prev k ≠ none → (((setNode (s.myptr j) (fun n => { n with wait := false }) s).mynode
          k).wait = true ↔ ¬AtHead k s.queue.tail)) ∧
        ∀ h, Adj h k s.queue.tail → s.prev k = some (s.myptr h)
      rw [hq, List.tail_cons, hmn]
      refine ⟨fun hn => (hpn hn).elim, fun _ => ?_, fun h hh => h₃ h (by rw [hq]; exact Or.inr hh)⟩
      by_cases hkj : k = j
      · subst hkj; simp [AtHead]
      · simp only [hkj, ↓reduceIte, hw, true_iff, AtHead, List.head?_cons, Option.some.injEq]
        exact fun e => hkj e.symm
    · change s.queue.tail.getLast? = some l at hl
      rw [next_setWait]
      exact hL l (by rw [hq, List.getLast?_cons_cons]; rw [hq] at hl; exact hl)
    · change s.queue.tail.Nodup
      rw [hq]; exact (List.nodup_cons.mp hnd).2
    · change ∀ k ∈ s.queue.tail, k < N
      rw [hq]; exact fun k hk => hlt k (List.mem_cons_of_mem _ hk)
    · change s.tail = s.queue.tail.getLast?.map s.myptr
      rw [hT, hq, List.tail_cons, List.getLast?_cons_cons]
    · change k ∈ s.queue.tail at hk
      rw [hq] at hk
      change k ∈ j :: t at hk
      have hki : k ≠ i := fun e => hiq (e ▸ hk)
      change ((setNode (s.myptr j) (fun n => { n with wait := false }) s).mynode k).next = none ∨
        ∃ j', ((setNode (s.myptr j) (fun n => { n with wait := false }) s).mynode k).next =
          some (s.myptr j') ∧ Adj k j' s.queue.tail
      rw [next_setWait, hq, List.tail_cons]
      rcases hN k (by rw [hq]; exact List.mem_cons_of_mem _ hk) with h | ⟨j', hj', hadj⟩
      · exact Or.inl h
      · rw [hq] at hadj
        rcases hadj with ⟨e, -⟩ | hadj
        · exact absurd e.symm hki
        · exact Or.inr ⟨j', hj', hadj⟩
  refine Comp.RGPTriple.of_stepping <| Comp.FTripleS.update (diagonal_le_guar N i)
      stable_m9 stable_out hinv ?_
    fun s hs => Or.inr ⟨hs.2, hinv s hs, ?_⟩
  · intro s hs
    obtain ⟨j, t, hq, hsj⟩ := shape s hs
    rw [freeSucc_of hsj]
    change i ∉ s.queue.tail
    have hnd := hs.2.2.2.1.1
    rw [hq] at hnd ⊢
    exact (List.nodup_cons.mp hnd).1
  · obtain ⟨j, t, hq, hsj⟩ := shape s hs
    obtain ⟨⟨_, _, hn, hl⟩, hI⟩ := hs
    have hPtr : Function.Injective s.myptr := hI.2.2.2.2.2
    have hnd := hI.2.2.1.1
    rw [hq] at hnd
    rw [freeSucc_of hsj]
    refine ⟨fun l hl => ⟨rfl, rfl, rfl, rfl, ?_, fun hne => ?_⟩, fun h => ?_,
      fun _ _ hne => (hne (by rw [next_setWait])).elim, fun _ _ h => ?_⟩
    · change QueueContract l s.queue s.queue.tail
      exact QueueContract.tail (by
        rw [hq, atHead_iff]; rintro ⟨_, he⟩; exact hl (List.cons.inj he).1.symm)
    · by_cases hlj : l = j
      · subst hlj
        have hkq : l ∈ s.queue := by rw [hq]; simp
        have hnh : ¬AtHead l s.queue := by
          rw [hq, atHead_iff]; rintro ⟨_, he⟩; exact hl (List.cons.inj he).1.symm
        refine ⟨hkq, hnh, ?_, (waits hI hkq hnh).1, by simp [setNode, St.mynode]⟩
        change AtHead l s.queue.tail
        rw [hq]; simp [AtHead]
      · exact (hne (by rw [mynode_setNode_ne hPtr hlj])).elim
    · exact (h (by rw [next_setWait])).elim
    · exact absurd (hl.trans h) hn

/-- The second block of release: unless the queue was emptied, free the successor. -/
theorem freeIfQueued_rg :
    Comp.RGPTriple (relRTC (Rely N i)) (Guar N i) (M11 i ∩ Invar N)
      (freeIfQueued i : Comp C Unit) fun _ => Out i ∩ Invar N := by
  refine (Comp.RGPTriple.check (diagonal_le_guar N i) stable_m11_test).bind fun b => ?_
  cases b
  · exact Comp.RGPTriple.pure_unit fun s ⟨⟨⟨h₁, _⟩, hb⟩, hI⟩ => ⟨h₁ (by simpa using hb), hI⟩
  · refine Comp.STriple.conseq (p := M9 i ∩ Invar N) ?_ (fun _ => le_rfl) rel6
    rintro s ⟨⟨⟨_, h₂⟩, hb⟩, hI⟩
    have hc : s.casResult i = false := by simpa using hb
    exact ⟨⟨hc, h₂ hc⟩, hI⟩

/-- Releasing (`mcs2_rel_overall`): from the head, to not queued. -/
theorem release_rg :
    Comp.RGPTriple (relRTC (Rely N i)) (Guar N i) (Held i ∩ Invar N) (release i : Comp C Unit)
      fun _ => Out i ∩ Invar N :=
  rel1.bind fun _ => rel2.bind fun _ => casOrWait_rg.bind fun _ => freeIfQueued_rg

/-- A thread (`mcs2_local_loop`): from not queued, it keeps to its guarantee forever. -/
theorem worker_rg (hi : i < N) :
    Comp.RGPTriple (relRTC (Rely N i)) (Guar N i) (Out i ∩ Invar N) (worker i : Comp C Unit)
      fun _ => ∅ := by
  unfold worker
  rw [Comp.RGPTriple.iff_fTriple]
  refine Comp.FTriple.bind (q₁ := fun _ => ∅) (Comp.FTriple.while_partial (C := C) _
    (I := fun _ => Out i ∩ Invar N) (fun _ => ?_) ()) fun _ => Comp.FTriple.pure subset_rfl
  exact Comp.FTripleS.bind (acquire_rgS hi) fun _ =>
    release_rg.bind fun _ => Comp.FTriple.pure (F := rgpFamily) subset_rfl

/-! ### All the threads (`mcs2_global`) -/

/-- Doing nothing is what every thread relies on. -/
theorem diagonal_le_rely (k : ℕ) : Set.diagonal St ⊆ Rely N k := by
  rintro ⟨x, y⟩ h
  change x = y at h
  subst h
  exact ⟨⟨contract_same rfl rfl rfl rfl rfl rfl, fun h => (h rfl).elim, fun _ _ => rfl,
    fun _ hh _ => hh⟩, id⟩

/-- One thread's guarantee is what every other relies on (`guar_implies_rely_lma`). -/
theorem guar_le_rely {j k : ℕ} (hjk : j ≠ k) : Guar N j ⊆ Rely N k := by
  rintro ⟨x, y⟩ (h | ⟨hx, hy, hc, gk₁, gk₂, gh⟩)
  · exact diagonal_le_rely k (show x = y from h.symm)
  have hnx : x.queue.Nodup := hx.2.2.1.1
  refine ⟨⟨hc k (Ne.symm hjk), fun hne => ?_, fun h hh => ?_, fun h hh hks => ?_⟩, fun _ => hy⟩
  · obtain ⟨hf, -, -, hkj⟩ := gk₂ k (Ne.symm hjk) (fun e => hne e.symm)
    have hkj' := QueueContract.adj_succ (hc k (Ne.symm hjk)).2.2.2.2.1 hnx hkj
    exact ⟨hkj'.mem.1, hkj'.not_last hy.2.2.1.1, hf⟩
  · by_contra hne
    by_cases hhj : h = j
    · subst hhj
      exact (gk₁ hne).1 hh.mem.1
    · obtain ⟨-, -, -, hhj'⟩ := gk₂ h hhj hne
      exact hjk (hhj'.unique_right hnx hh)
  · by_cases hhj : h = j
    · subst hhj
      exact gh k hh hks
    · exact QueueContract.adj_succ (hc h hhj).2.2.2.2.1 hnx hh

/-- The start establishes the invariant (`init_invar`), and every thread starts not queued. -/
theorem init_pre (s : St) (hs : s ∈ Init) : ∀ j < N, s ∈ Out j ∩ Invar N := by
  obtain ⟨hq, ht, -, hm⟩ := hs
  intro j _
  have hPtr : Function.Injective s.myptr := fun a b h => by rwa [hm, hm] at h
  refine ⟨by simp [Out, hq], fun k hk => ?_, fun l hl => ?_, by simp [InvQueue, hq], ?_,
    fun k hk => ?_, hPtr⟩
  · rw [hq] at hk; exact absurd hk List.not_mem_nil
  · change s.queue.getLast? = some l at hl
    simp [hq] at hl
  · change s.tail = s.queue.getLast?.map s.myptr
    rw [ht, hq]; rfl
  · rw [hq] at hk; exact absurd hk List.not_mem_nil

/-- **The MCS lock** (`mcs2_global`): `N` threads, each acquiring and releasing forever, from the
start, with nothing else running, keep to their guarantees; none ever ends. -/
theorem mcs2 (hN : 0 < N) :
    Comp.RGPTriple (Set.diagonal St) Set.univ Init (Comp.parN worker N : Comp C Unit)
      fun _ => ∅ := by
  have h := Comp.RGPTriple.parN (N := N) (m := worker (C := C)) (R := fun i => relRTC (Rely N i))
    (G := Guar N) (P := fun i => Out i ∩ Invar N) (Q := fun _ => ∅) (fun i hi => worker_rg hi)
    (fun i _ => (diagonal_le_rely i).trans (subset_relRTC _))
    (fun j _ k _ hjk => (guar_le_rely hjk).trans (subset_relRTC _)) N le_rfl
  refine Comp.STriple.conseq (fun s hs => init_pre s hs) (fun _ => rgp_mono ?_)
    (h.mono_rg (fun x hx => Or.inl hx) (Set.subset_univ _))
  rintro _ h
  exact h 0 hN

end V2






end Showcase.MCS
