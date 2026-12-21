import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup

/-!
# The concurrent queue's contract

The contract of a queue of distinct threads, as in `RG_Locks.Concurrent_Queue_Contract` (AFP,
Colvin, Heiner, Höfner, Su): a thread is added to or removed from the queue only by itself, those
before it only leave, from the front, and others only join, at the back. And the lemmas the
queue locks of S16 and S17 use about neighbours in the queue (`sublist [h,i]` there), how the
contract keeps them, and joining and leaving.
-/

namespace Showcase.Queue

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

theorem QueueContract.refl (i : ℕ) (xs : List ℕ) : QueueContract i xs xs :=
  ⟨Iff.rfl, fun _ _ => ⟨List.suffix_refl _, List.prefix_refl _⟩⟩

theorem QueueContract.trans {i : ℕ} {xs ys zs : List ℕ} (h₁ : QueueContract i xs ys)
    (h₂ : QueueContract i ys zs) : QueueContract i xs zs :=
  ⟨h₁.1.trans h₂.1, fun hx hz =>
    have hy := h₁.1.mp hx
    ⟨(h₂.2 hy hz).1.trans (h₁.2 hx hy).1, (h₁.2 hx hy).2.trans (h₂.2 hy hz).2⟩⟩

/-! ### Lemmas on the queue (`Concurrent_Queue_Contract`) -/

theorem prefixBefore_cons_self (i : ℕ) (t : List ℕ) : prefixBefore (i :: t) i = [] := by
  simp [prefixBefore]

theorem atHead_iff {i : ℕ} {xs : List ℕ} : AtHead i xs ↔ ∃ t, xs = i :: t := by
  cases xs <;> simp [AtHead, eq_comm]

/-- The head is in the queue. -/
theorem AtHead.mem {k : ℕ} {q : List ℕ} (h : AtHead k q) : k ∈ q := by
  obtain ⟨t, rfl⟩ := atHead_iff.mp h
  exact List.mem_cons_self ..

/-- Joining at the back: the head is the old one, or the newcomer to an empty queue. -/
theorem atHead_append_iff {k j : ℕ} {q : List ℕ} :
    AtHead k (q ++ [j]) ↔ AtHead k q ∨ q = [] ∧ k = j := by
  cases q <;> simp [AtHead, eq_comm]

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

/-- The head leaving keeps the contract of every other thread. -/
theorem QueueContract.tail_cons {i j : ℕ} {t : List ℕ} (h : j ≠ i) :
    QueueContract j (i :: t) t :=
  QueueContract.tail (xs := i :: t) (by simp [AtHead, Ne.symm h])

attribute [grind .] QueueContract.refl QueueContract.enq QueueContract.tail_cons

/-- Updating a function where a list does not reach leaves its map alone. -/
theorem map_update_of_not_mem {α β : Type*} [DecidableEq α] {f : α → β} {l : List α} {i : α}
    {v : β} (h : i ∉ l) : l.map (Function.update f i v) = l.map f :=
  List.map_congr_left fun j hj => Function.update_of_ne (by rintro rfl; exact h hj) _ _

/-! ### Neighbours in the queue (`Helpers_Lists_Option`, `Concurrent_Queue_Contract`) -/

/-- `h` is immediately before `i` in the queue (`sublist [h,i]`). -/
def Adj (h i : ℕ) : List ℕ → Prop
  | [] => False
  | a :: t => (a = h ∧ t.head? = some i) ∨ Adj h i t

theorem adj_iff {h i : ℕ} {xs : List ℕ} : Adj h i xs ↔ ∃ ps ss, xs = ps ++ h :: i :: ss := by
  induction xs with
  | nil => simp [Adj]
  | cons a t ih =>
    constructor
    · rintro (⟨rfl, ht⟩ | ht)
      · obtain _ | ⟨b, t⟩ := t
        · simp at ht
        · obtain rfl : b = i := by simpa using ht
          exact ⟨[], t, rfl⟩
      · obtain ⟨ps, ss, rfl⟩ := ih.mp ht
        exact ⟨a :: ps, ss, rfl⟩
    · rintro ⟨_ | ⟨b, ps⟩, ss, he⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj he
        exact Or.inl ⟨rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj he
        exact Or.inr (ih.mpr ⟨ps, ss, rfl⟩)

theorem Adj.mem {h i : ℕ} {xs : List ℕ} (hx : Adj h i xs) : h ∈ xs ∧ i ∈ xs := by
  obtain ⟨ps, ss, rfl⟩ := adj_iff.mp hx
  simp

theorem Adj.tail {h i : ℕ} {xs : List ℕ} (hx : Adj h i xs.tail) : Adj h i xs := by
  cases xs with
  | nil => exact hx
  | cons a t => exact Or.inr hx

/-- A thread with a predecessor is not at the head (`sublist_ij_j_not_hd`). -/
theorem Adj.not_atHead {h i : ℕ} {xs : List ℕ} (hnd : xs.Nodup) (hx : Adj h i xs) :
    ¬AtHead i xs := by
  intro hh
  obtain ⟨t, rfl⟩ := atHead_iff.mp hh
  have hit : i ∉ t := (List.nodup_cons.mp hnd).1
  rcases hx with ⟨rfl, ht⟩ | ht
  · obtain _ | ⟨b, t⟩ := t
    · simp at ht
    · obtain rfl : b = i := by simpa using ht
      exact hit (List.mem_cons_self ..)
  · exact hit ht.mem.2

/-- A queued thread not at the head has a predecessor (`in_queue_not_hd_pred`). -/
theorem exists_adj_of_not_atHead {i : ℕ} {xs : List ℕ} (hi : i ∈ xs) (hh : ¬AtHead i xs) :
    ∃ h, Adj h i xs := by
  induction xs with
  | nil => simp at hi
  | cons a t ih =>
    have hai : a ≠ i := fun e => hh (atHead_iff.mpr ⟨t, e ▸ rfl⟩)
    have hit : i ∈ t := (List.mem_cons.mp hi).resolve_left (Ne.symm hai)
    by_cases ht : AtHead i t
    · exact ⟨a, Or.inl ⟨rfl, ht⟩⟩
    · obtain ⟨h, hx⟩ := ih hit ht
      exact ⟨h, Or.inr hx⟩

/-- A thread has one predecessor. -/
theorem Adj.unique_left {h h' i : ℕ} {xs : List ℕ} (hnd : xs.Nodup) (hx : Adj h i xs)
    (hx' : Adj h' i xs) : h = h' := by
  induction xs with
  | nil => exact hx.elim
  | cons a t ih =>
    have hnt := (List.nodup_cons.mp hnd).2
    rcases hx with ⟨rfl, ht⟩ | ht <;> rcases hx' with ⟨rfl, ht'⟩ | ht'
    · rfl
    · exact absurd ht (ht'.not_atHead hnt)
    · exact absurd ht' (ht.not_atHead hnt)
    · exact ih hnt ht ht'

/-- A thread has one successor. -/
theorem Adj.unique_right {i j j' : ℕ} {xs : List ℕ} (hnd : xs.Nodup) (hx : Adj i j xs)
    (hx' : Adj i j' xs) : j = j' := by
  induction xs with
  | nil => exact hx.elim
  | cons a t ih =>
    have ⟨hat, hnt⟩ := List.nodup_cons.mp hnd
    rcases hx with ⟨ha, ht⟩ | ht <;> rcases hx' with ⟨ha', ht'⟩ | ht'
    · exact Option.some_inj.mp (ht.symm.trans ht')
    · exact absurd ht'.mem.1 (ha ▸ hat)
    · exact absurd ht.mem.1 (ha' ▸ hat)
    · exact ih hnt ht ht'

/-- A thread with a successor is not last (`sublist_ij_i_not_last`). -/
theorem Adj.not_last {i j : ℕ} {xs : List ℕ} (hnd : xs.Nodup) (hx : Adj i j xs) :
    xs.getLast? ≠ some i := by
  obtain ⟨ps, ss, rfl⟩ := adj_iff.mp hx
  intro hl
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_cons_cons] at hl
  have hmem : i ∈ j :: ss := List.mem_of_getLast? hl
  rw [List.nodup_append] at hnd
  exact (List.nodup_cons.mp hnd.2.1).1 hmem

/-- Neighbours are different threads. -/
theorem Adj.ne {h i : ℕ} {xs : List ℕ} (hnd : xs.Nodup) (hx : Adj h i xs) : h ≠ i := by
  rintro rfl
  obtain ⟨ps, ss, rfl⟩ := adj_iff.mp hx
  rw [List.nodup_append] at hnd
  exact (List.nodup_cons.mp hnd.2.1).1 (List.mem_cons_self ..)

/-- A queued thread not last has a successor (`opt_last_not_none`). -/
theorem exists_adj_of_not_last {i : ℕ} {xs : List ℕ} (hi : i ∈ xs) (hl : xs.getLast? ≠ some i) :
    ∃ j, Adj i j xs := by
  induction xs with
  | nil => simp at hi
  | cons a t ih =>
    obtain _ | ⟨b, u⟩ := t
    · simp_all
    by_cases hai : a = i
    · exact ⟨b, Or.inl ⟨hai, rfl⟩⟩
    · have hit : i ∈ b :: u := (List.mem_cons.mp hi).resolve_left (Ne.symm hai)
      rw [List.getLast?_cons_cons] at hl
      obtain ⟨j, hx⟩ := ih hit hl
      exact ⟨j, Or.inr hx⟩

/-- Joining at the back: neighbours before stay neighbours. -/
theorem Adj.append {h i t : ℕ} {xs : List ℕ} (hx : Adj h i xs) : Adj h i (xs ++ [t]) := by
  obtain ⟨ps, ss, rfl⟩ := adj_iff.mp hx
  exact adj_iff.mpr ⟨ps, ss ++ [t], by simp⟩

/-- Joining at the back: the newcomer's predecessor was last (`sublist_ij_opt_last`), and other
neighbours were neighbours before. -/
theorem adj_append {h i t : ℕ} {xs : List ℕ} (hx : Adj h i (xs ++ [t])) :
    Adj h i xs ∨ (xs.getLast? = some h ∧ i = t) := by
  induction xs with
  | nil =>
    rcases hx with ⟨_, hh⟩ | hh
    · simp at hh
    · exact hh.elim
  | cons a u ih =>
    rcases hx with ⟨rfl, ht⟩ | ht
    · obtain _ | ⟨b, u⟩ := u
      · exact Or.inr ⟨rfl, (by simpa using ht : t = i).symm⟩
      · left
        exact Or.inl ⟨rfl, by simpa using ht⟩
    · rcases ih ht with hu | ⟨hl, rfl⟩
      · exact Or.inl (Or.inr hu)
      · obtain _ | ⟨b, u⟩ := u
        · simp at hl
        · exact Or.inr ⟨by rw [List.getLast?_cons_cons]; exact hl, rfl⟩

/-- Joining at the back: the neighbours are the old ones, and the old last and the newcomer. -/
theorem adj_append_iff {h k j : ℕ} {q : List ℕ} :
    Adj h k (q ++ [j]) ↔ Adj h k q ∨ q.getLast? = some h ∧ k = j := by
  refine ⟨adj_append, fun hh => hh.elim Adj.append fun ⟨hl, e⟩ => ?_⟩
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl
  exact adj_iff.mpr ⟨ys, [], by simp [e]⟩

/-- The head's successor is the next head. -/
theorem Adj.head_tail {i j : ℕ} {xs : List ℕ} (hnd : xs.Nodup) (hh : AtHead i xs)
    (hx : Adj i j xs) : xs.tail.head? = some j := by
  obtain ⟨t, rfl⟩ := atHead_iff.mp hh
  rcases hx with ⟨-, ht⟩ | ht
  · exact ht
  · exact absurd ht.mem.1 (List.nodup_cons.mp hnd).1

/-- A thread both first and last is alone (`opt_last_at_head`). -/
theorem eq_singleton_of_last {i : ℕ} {xs : List ℕ} (hnd : xs.Nodup) (hh : AtHead i xs)
    (hl : xs.getLast? = some i) : xs = [i] := by
  obtain ⟨_ | ⟨b, u⟩, rfl⟩ := atHead_iff.mp hh
  · rfl
  · rw [List.getLast?_cons_cons] at hl
    exact absurd (List.mem_of_getLast? hl) (List.nodup_cons.mp hnd).1

theorem prefixBefore_append {i : ℕ} {ps ss : List ℕ} (hi : i ∉ ps) :
    prefixBefore (ps ++ i :: ss) i = ps := by
  induction ps with
  | nil => simp [prefixBefore]
  | cons a ps ih =>
    have hai : a ≠ i := fun e => hi (e ▸ List.mem_cons_self ..)
    simp_all [prefixBefore]

theorem suffixAfter_append {i : ℕ} {ps ss : List ℕ} (hi : i ∉ ps) :
    suffixAfter (ps ++ i :: ss) i = ss := by
  induction ps with
  | nil => simp [suffixAfter]
  | cons a ps ih =>
    have hai : a ≠ i := fun e => hi (e ▸ List.mem_cons_self ..)
    simp_all [suffixAfter]

theorem decomp {i : ℕ} {xs : List ℕ} (hi : i ∈ xs) :
    xs = prefixBefore xs i ++ i :: suffixAfter xs i := by
  induction xs with
  | nil => simp at hi
  | cons a t ih =>
    by_cases hai : a = i
    · subst hai; simp [prefixBefore, suffixAfter]
    · have hit : i ∈ t := (List.mem_cons.mp hi).resolve_left (Ne.symm hai)
      have := ih hit
      simp only [prefixBefore, suffixAfter] at this ⊢
      simp only [List.takeWhile_cons, List.dropWhile_cons, ne_eq, hai, not_false_eq_true,
        decide_true]
      exact congrArg _ this

theorem not_mem_prefix {i : ℕ} {ps ss : List ℕ} (hnd : (ps ++ i :: ss).Nodup) : i ∉ ps :=
  fun h => List.disjoint_of_nodup_append hnd h (List.mem_cons_self ..)

/-- Others keep a thread's predecessor (`queue_contract_preserves_sublist_pred`). -/
theorem QueueContract.adj_pred {h i : ℕ} {xs ys : List ℕ} (hq : QueueContract i xs ys)
    (hy : ys.Nodup) (hx : Adj h i ys) : Adj h i xs := by
  obtain ⟨ps, ss, rfl⟩ := adj_iff.mp hx
  have hiy : i ∈ ps ++ h :: i :: ss := by simp
  have hix := hq.1.mpr hiy
  have hs := (hq.2 hix hiy).1
  rw [show ps ++ h :: i :: ss = (ps ++ [h]) ++ i :: ss by simp,
    prefixBefore_append (not_mem_prefix (by simpa using hy))] at hs
  obtain ⟨a, ha⟩ := hs
  rw [decomp hix, ← ha]
  exact adj_iff.mpr ⟨a ++ ps, suffixAfter xs i, by simp⟩

/-- Others keep a thread's successor (`queue_contract_preserves_sublist_succ`). -/
theorem QueueContract.adj_succ {i j : ℕ} {xs ys : List ℕ} (hq : QueueContract i xs ys)
    (hnx : xs.Nodup) (hx : Adj i j xs) : Adj i j ys := by
  obtain ⟨ps, ss, rfl⟩ := adj_iff.mp hx
  have hix : i ∈ ps ++ i :: j :: ss := by simp
  have hiy := hq.1.mp hix
  have hs := (hq.2 hix hiy).2
  rw [suffixAfter_append (not_mem_prefix hnx)] at hs
  obtain ⟨b, hb⟩ := hs
  rw [decomp hiy, ← hb]
  exact adj_iff.mpr ⟨prefixBefore ys i, ss ++ b, by simp⟩

end Showcase.Queue
