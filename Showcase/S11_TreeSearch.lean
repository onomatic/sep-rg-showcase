import RGAlgebra
import SepRG
import Obs

/-!
# 11. Searching a binary search tree, under one lock and hand over hand

A binary search tree is searched while other threads insert keys into it. The specification is
the naive sequential search on a plain tree; it is refined by two concurrent implementations
that use locks.

* **The specification.** A tree is stored by position: a slot for each path of left and right
  turns from the root, holding a key or nothing (`Slots`). The naive search walks down from the
  root, comparing, until it finds the key or an empty slot. Alone, on a binary search tree, it
  says exactly whether the key is in the tree, and changes nothing (`naive_spec`).
* **The real state** adds locks: one for each slot, and one for the whole tree (`Tree`). The
  concurrent programs are written over it: each step is a function of the real state, applied
  through a lens (`atomicOn`), so a program cannot touch anything else.
* **The proofs** run the same programs on the real state paired with a ghost set of the keys
  whose insertion has finished (`St`, through `realLens`). No program reads or writes it; it is
  there because the writers' discipline is about history. A rely relates two states, and "a key
  once written in full never changes, even while a writer holds its slot's lock" cannot be said
  of two states without a record of which keys are finished.
* **The writers** are the environment, given as a rely for each locking discipline (`RelyC`,
  `RelyF`): they never take or release the searcher's locks, never change what the searcher
  holds, only add keys and never move a finished one, and keep the finished keys a binary search
  tree. Where they hold a lock they may leave a key half written: a search that read it unlocked
  could answer yes for a key never inserted. The searcher, in turn, changes only its own locks
  (`GuarC`, `GuarF`).
* **Coarse-grained.** Take the lock of the whole tree, run the naive search, release
  (`coarse_rg`). While the searcher holds the lock the writers do nothing and nothing is half
  written, so the slots are a binary search tree of the finished keys (`ordered_of_valid`), and
  the specification's proof is reused unchanged, under S10's rule for a critical section
  (`Comp.RGPTriple.restrict`).
* **Fine-grained.** Hand over hand: hold the lock of the slot being looked at, take the lock of
  the next before releasing it (`fine_rg`). Writers may work elsewhere in the tree all the
  while. The loop's invariant: the key, if it was inserted at the start, lies below the slot
  held, and it stays there, as finished keys never move.

Both are partial correctness (`Comp.RGPTriple`): a writer may hold a lock forever, and then the
search waits forever. Both meet the same answer (`Answer`, `coarse_answer`, `fine_answer`); they
differ in the locks they hold and the discipline they assume of the writers.

The programs are written for any state with a lens onto the real state, and run on the real
state alone as `coarse (wholeLens Tree) k` and `fine (wholeLens Tree) k`. The ghost set is erased
by a theorem: the real program, run on the proofs' state with its own steps keeping the ghost
set, refines the program the proofs are about, so it answers alike (`coarse_real`, `fine_real`).
Pushing forward onto the real state then hides the ghost set from the statement too
(`coarse_tree`, `fine_tree`). Among writers keeping to the discipline, what is seen of the
real program is a specification over the real state alone: the searcher's steps are guarantee
steps seen on the real state, and its answer holds of the real tree at the end (`TreeAnswer`).

The writers are programs too, many of them, each with its own name (`Showcase.S11_TreeWriters`):
they keep to the rely, and the searcher beside them is a specification over the real state alone.

Reading the statements: `Comp.RGPTriple r g P m Q` says that from a state in `P`, under rely `r`,
`m` keeps to guarantee `g`, and if it ends with result `b`, it ends in `Q b` (S10).
-/

namespace Showcase.TreeSearch

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra SepRG SepAlg Optics

/-! ## The specification: the naive search on a plain tree -/

/-- Where a slot is: the turns from the root, `false` to the left and `true` to the right. -/
abbrev Path := List Bool

/-- A tree stored by position: the key in each slot, if any. -/
abbrev Slots := Path → Option ℕ

/-- The keys in a tree. -/
def keys (t : Slots) : Set ℕ := {k | ∃ q, t q = some k}

/-- A binary search tree: the slot above a full slot is full, and the keys below a slot are
smaller to its left and larger to its right. -/
structure Ordered (t : Slots) : Prop where
  parent : ∀ p d x, t (p ++ [d]) = some x → ∃ y, t p = some y
  order : ∀ p d r x y, t p = some x → t (p ++ d :: r) = some y → if d then x < y else y < x

theorem Ordered.full_of_prefix {t : Slots} (h : Ordered t) (p : Path) :
    ∀ r x, t (p ++ r) = some x → ∃ y, t p = some y := by
  intro r
  induction r using List.reverseRecOn with
  | nil => exact fun x hx => ⟨x, by simpa using hx⟩
  | append_singleton r d ih =>
    intro x hx
    obtain ⟨y, hy⟩ := h.parent _ d x (by rwa [← List.append_assoc] at hx)
    exact ih y hy

/-- The key `k`, if in the tree, is at or below slot `p`. -/
def Below (t : Slots) (k : ℕ) (p : Path) : Prop := ∀ q, t q = some k → p <+: q

theorem below_root (t : Slots) (k : ℕ) : Below t k [] := fun _ _ => List.nil_prefix

/-- Past a slot holding another key, the search turns the way the key lies. -/
theorem below_step {t : Slots} {k x : ℕ} {p : Path} (h : Ordered t) (hp : t p = some x)
    (hne : k ≠ x) (hb : Below t k p) : Below t k (p ++ [decide (x < k)]) := by
  intro q hq
  obtain ⟨r, rfl⟩ := hb q hq
  rcases r with _ | ⟨d, r⟩
  · simp only [List.append_nil] at hq
    exact absurd (Option.some_injective _ (hq.symm.trans hp)) hne
  have ho := h.order p d r x k hp hq
  have hd : d = decide (x < k) := by
    cases d
    · simp_all
      omega
    · simp_all
  subst hd
  exact (List.prefix_append_right_inj p).mpr (List.prefix_cons_inj _ |>.mpr List.nil_prefix)

/-- At an empty slot, the key is not in the tree. -/
theorem not_mem_of_below {t : Slots} {k : ℕ} {p : Path} (h : Ordered t) (hp : t p = none)
    (hb : Below t k p) : k ∉ keys t := by
  rintro ⟨q, hq⟩
  obtain ⟨r, rfl⟩ := hb q hq
  obtain ⟨y, hy⟩ := h.full_of_prefix p r k hq
  simp_all

section Naive

variable {σ : Type} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set σ)] [SyncSteps C σ]

/-- Read slot `p` of the tree `slots` sees in the state, in one step. -/
noncomputable def readSlot (slots : σ → Slots) (p : Path) : Comp C (Option ℕ) :=
  Comp.atomic fun s => (slots s p, s)

/-- The naive search: walk down from the root, comparing, until the key or an empty slot. It
reads the tree `slots` sees in the state, and nothing else. -/
noncomputable def naive (slots : σ → Slots) (k : ℕ) : Comp C Bool := do
  let mut p : Path := []
  let mut found := false
  repeat
    let v ← readSlot slots p
    if v = none then break
    if v = some k then
      found := true
      break
    p := p ++ [decide (v.getD 0 < k)]
  return found

/-- With no interference, nothing changes. -/
theorem eq_of_rtc_diag {s y : σ} (h : (s, y) ∈ relRTC (Set.diagonal σ ∪ Set.diagonal σ)) :
    y = s :=
  (relRTC_subset (t := Set.diagonal σ) (Set.union_subset subset_rfl subset_rfl) h).symm

/-- Reading a slot, with no interference: the value read is the slot's, and nothing changes. -/
theorem read_diag {s y : σ} {slots : σ → Slots} {p : Path} {a : Option ℕ}
    (h : (s, y) ∈ (SetRel.comp (Set.diagonal σ) {y | (slots y.1 p, y.1) = (a, y.2)}).comp
      (Set.diagonal σ)) : a = slots s p ∧ y = s := by
  obtain ⟨m, ⟨n, hsn, hnm⟩, hmy⟩ := h
  change s = n at hsn
  change m = y at hmy
  subst hsn hmy
  simp only [Set.mem_ofPred_eq, Prod.mk.injEq] at hnm
  exact ⟨hnm.1.symm, hnm.2.symm⟩

/-- The naive search, with no interference, wherever the tree is kept: on a binary search tree it
answers whether `k` is in it. Nothing changes, so anything else true of the state, `I`, stays
true. -/
theorem naive_seq (slots : σ → Slots) (k : ℕ) (I : Set σ) :
    Comp.RGPTriple (Set.diagonal σ) (Set.diagonal σ) {s | Ordered (slots s) ∧ s ∈ I}
      (naive slots k : Comp C Bool) fun r => {s | s ∈ I ∧ (r = true ↔ k ∈ keys (slots s))} := by
  unfold naive readSlot
  rg_vcgen [fun b c => rgp (Set.diagonal σ) (Set.diagonal σ)
    {x | Ordered (slots x.1) ∧ x.1 ∈ I ∧ Below (slots x.1) k b.1 ∧ b.2 = false →
      x.2 ∈ I ∧ (c.2 = true ↔ k ∈ keys (slots x.2))}]
  case step =>
    intro s
    refine ⟨fun a y ⟨_, hr⟩ => ?_, fun _ _ => rfl⟩
    obtain ⟨rfl, rfl⟩ := read_diag hr
    refine ⟨?_, fun hn => ⟨?_, ?_⟩⟩
    · rintro hn ⟨ho, hI, hb, hf⟩
      refine ⟨hI, ?_⟩
      rw [hf]
      simp only [Bool.false_eq_true, false_iff]
      exact not_mem_of_below ho hn hb
    · rintro hk ⟨-, hI, -, -⟩
      exact ⟨hI, iff_of_true (by simp) ⟨b.1, hk⟩⟩
    · rintro hk c y ⟨hy, hc⟩ ⟨ho, hI, hb, hf⟩
      obtain rfl := eq_of_rtc_diag hy
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hn
      rw [hx] at hk
      rw [hx, Option.getD_some] at hc
      exact hc ⟨ho, hI, below_step ho hx (fun e => hk (by rw [e])) hb, hf⟩
  case vc =>
    rintro s ⟨ho, hI⟩ b y ⟨hy, hc⟩
    obtain rfl := eq_of_rtc_diag hy
    exact hc ⟨ho, hI, below_root _ k⟩

/-- A weaker postcondition. -/
theorem rgp_post {β : Type} {r g : Set (σ × σ)} {p : Set σ} {m : Comp C β}
    {q q' : β → Set σ} (h : Comp.RGPTriple r g p m q) (hq : ∀ b s, s ∈ q b → s ∈ q' b) :
    Comp.RGPTriple r g p m q' :=
  Comp.STriple.conseq subset_rfl (fun b => rgp_mono fun x hx => hq b x.2 hx) h

end Naive

section Spec

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set Slots)] [SyncSteps C Slots]

/-- **The specification.** The naive search on a plain tree, alone: from a binary search tree `t`,
it answers whether `k` is in `t`, and changes nothing. -/
theorem naive_spec (k : ℕ) (t : Slots) :
    Comp.RGPTriple (Set.diagonal Slots) (Set.diagonal Slots) {s | s = t ∧ Ordered t}
      (naive id k : Comp C Bool) fun r => {s | s = t ∧ (r = true ↔ k ∈ keys t)} := by
  refine Comp.STriple.conseq ?_ (fun _ => le_rfl) (rgp_post (naive_seq id k {t}) ?_)
  · rintro s ⟨rfl, ho⟩
    exact ⟨ho, rfl⟩
  · rintro r s ⟨hs, hr⟩
    change s = t at hs
    subst hs
    exact ⟨rfl, hr⟩

end Spec

/-! ## The real state, and the state of the proofs -/

/-- Who holds a lock: the searcher, or one of the writers, each with its own name. -/
inductive Owner
  | me
  | writer (i : ℕ)
  deriving DecidableEq

/-- The real state the threads share: a tree, with a lock for each slot and one for the whole
tree. -/
structure Tree where
  /-- The key in each slot, if any. -/
  slot : Slots
  /-- The lock of each slot. -/
  lock : Path → Option Owner
  /-- The lock of the whole tree. -/
  glock : Option Owner

/-- The state of the proofs: the real state, and a ghost set of the keys whose insertion has
finished. No program reads or writes it. -/
structure St where
  /-- The real state. -/
  real : Tree
  /-- The keys whose insertion has finished. -/
  ghost : Set ℕ

/-- The programs see the proofs' state through this lens: the real state alone. -/
def realLens : LawfulLens St Tree where
  get := St.real
  set s t := { s with real := t }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

@[simp] theorem realLens_get (s : St) : realLens.get s = s.real := rfl

@[simp] theorem realLens_set (s : St) (t : Tree) : realLens.set s t = { s with real := t } := rfl

/-- Slot `p` holds a finished key. -/
def Settled (s : St) (p : Path) : Prop := ∃ x, s.real.slot p = some x ∧ x ∈ s.ghost

/-- The finished keys form a binary search tree: every finished key is in a slot, the slot above
a finished key holds one, and the finished keys below a slot are smaller to its left and larger
to its right. -/
structure Good (s : St) : Prop where
  complete : ∀ k ∈ s.ghost, ∃ q, s.real.slot q = some k
  parent : ∀ p d, Settled s (p ++ [d]) → Settled s p
  order : ∀ p d r x y, s.real.slot p = some x → x ∈ s.ghost → s.real.slot (p ++ d :: r) = some y →
    y ∈ s.ghost → if d then x < y else y < x

/-- Every slot is empty or holds a finished key: nothing is half written. -/
def AllValid (s : St) : Prop := ∀ q, s.real.slot q = none ∨ Settled s q

/-! ### Facts about the finished keys -/

/-- Being a search tree is about the slots and the finished keys alone, not the locks. -/
theorem Good.congr {s t : St} (h : Good s) (hs : t.real.slot = s.real.slot)
    (hg : t.ghost = s.ghost) : Good t := by
  obtain ⟨⟨_, _, _⟩, _⟩ := s
  obtain ⟨⟨_, _, _⟩, _⟩ := t
  simp only at hs hg
  subst hs hg
  exact ⟨h.complete, h.parent, h.order⟩

theorem Good.settled_of_prefix {s : St} (h : Good s) (p : Path) :
    ∀ t, Settled s (p ++ t) → Settled s p := by
  intro t
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t d ih =>
    intro hs
    exact ih (h.parent _ d (by rwa [← List.append_assoc] at hs))

/-- A finished key is in one slot only. -/
theorem Good.unique {s : St} (h : Good s) {k : ℕ} (hk : k ∈ s.ghost) :
    ∀ q a q', s.real.slot (a ++ q) = some k → s.real.slot (a ++ q') = some k → q = q' := by
  intro q
  induction q with
  | nil =>
    intro a q' hq hq'
    rcases q' with _ | ⟨d, r⟩
    · rfl
    · have := h.order a d r k k (by simpa using hq) hk hq' hk
      cases d <;> simp at this
  | cons e q ih =>
    intro a q' hq hq'
    rcases q' with _ | ⟨e', q'⟩
    · have := h.order a e q k k (by simpa using hq') hk hq hk
      cases e <;> simp at this
    by_cases he : e = e'
    · subst he
      congr 1
      exact ih (a ++ [e]) q' (by simpa using hq) (by simpa using hq')
    · obtain ⟨z, hz, hzg⟩ := h.settled_of_prefix a (e :: q) ⟨k, hq, hk⟩
      have h₁ := h.order a e q z k hz hzg hq hk
      have h₂ := h.order a e' q' z k hz hzg hq' hk
      cases e <;> cases e' <;> simp_all <;> omega

/-- With nothing half written, the slots are a binary search tree of exactly the finished keys:
what the specification needs. -/
theorem ordered_of_valid {s : St} (hg : Good s) (hv : AllValid s) :
    Ordered s.real.slot ∧ keys s.real.slot = s.ghost := by
  have mem (q : Path) (z : ℕ) (hz : s.real.slot q = some z) : z ∈ s.ghost := by
    rcases hv q with h | ⟨z', hz', hzg⟩
    · simp_all
    · rw [hz] at hz'
      cases hz'
      exact hzg
  refine ⟨⟨fun p d x hx => ?_, fun p d r x y hx hy => hg.order p d r x y hx (mem _ _ hx) hy
    (mem _ _ hy)⟩, Set.ext fun k => ⟨fun ⟨q, hq⟩ => mem q k hq, hg.complete k⟩⟩
  obtain ⟨y, hy, -⟩ := hg.parent p d ⟨x, hx, mem _ _ hx⟩
  exact ⟨y, hy⟩

/-! ### The hand-over-hand search's invariant

`BelowG s k G p`: if `k` was finished by the time `G` was taken, it lies at or below slot `p`. -/

/-- The key `k`, if in `G`, is at or below slot `p`. -/
def BelowG (s : St) (k : ℕ) (G : Set ℕ) (p : Path) : Prop :=
  ∀ q, s.real.slot q = some k → k ∈ G → p <+: q

theorem belowG_root (s : St) (k : ℕ) (G : Set ℕ) : BelowG s k G [] :=
  fun _ _ _ => List.nil_prefix

/-- Past a slot holding another finished key, the search turns the way the key lies. -/
theorem belowG_step {s : St} {k x : ℕ} {G : Set ℕ} {p : Path} (h : Good s) (hG : G ⊆ s.ghost)
    (hp : s.real.slot p = some x) (hx : x ∈ s.ghost) (hne : k ≠ x) (hb : BelowG s k G p) :
    BelowG s k G (p ++ [decide (x < k)]) := by
  intro q hq hk
  obtain ⟨t, rfl⟩ := hb q hq hk
  rcases t with _ | ⟨d, r⟩
  · simp only [List.append_nil] at hq
    exact absurd (Option.some_injective _ (hq.symm.trans hp)) hne
  have ho := h.order p d r x k hp hx hq (hG hk)
  have hd : d = decide (x < k) := by
    cases d
    · simp_all
      omega
    · simp_all
  subst hd
  exact (List.prefix_append_right_inj p).mpr (List.prefix_cons_inj _ |>.mpr List.nil_prefix)

/-- At an empty slot, the key was not in `G`. -/
theorem not_mem_of_belowG {s : St} {k : ℕ} {G : Set ℕ} {p : Path} (h : Good s)
    (hG : G ⊆ s.ghost) (hp : s.real.slot p = none) (hb : BelowG s k G p) : k ∉ G := by
  intro hk
  obtain ⟨q, hq⟩ := h.complete k (hG hk)
  obtain ⟨t, rfl⟩ := hb q hq hk
  obtain ⟨_, hx, -⟩ := h.settled_of_prefix p t ⟨k, hq, hG hk⟩
  simp_all

/-- Finished keys never move, so where the key lies stays true as keys are inserted. -/
theorem belowG_stable {s t : St} {k : ℕ} {G : Set ℕ} {p : Path} (hs : Good s) (ht : Good t)
    (hG : G ⊆ s.ghost) (hgh : s.ghost ⊆ t.ghost)
    (hstay : ∀ q, Settled s q → t.real.slot q = s.real.slot q)
    (hb : BelowG s k G p) : BelowG t k G p := by
  intro q hq hk
  obtain ⟨q₀, hq₀⟩ := hs.complete k (hG hk)
  have ht₀ : t.real.slot q₀ = some k := (hstay q₀ ⟨k, hq₀, hG hk⟩).trans hq₀
  have := ht.unique (hgh (hG hk)) q [] q₀ (by simpa using hq) (by simpa using ht₀)
  subst this
  exact hb q hq₀ hk

theorem settled_of_mono {s t : St} {q : Path} (hgh : s.ghost ⊆ t.ghost)
    (hq : t.real.slot q = s.real.slot q) (h : Settled s q) : Settled t q :=
  let ⟨x, hx, hxg⟩ := h
  ⟨x, hq.trans hx, hgh hxg⟩

/-! ### Steps of the real state -/

section Steps

variable {σ : Type} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set σ)] [SyncSteps C σ]

/-- A step of the real state, in one atomic step, seen through `v`: the program changes the real
state by `f`, and nothing else. -/
noncomputable def atomicOn {β : Type} (v : LawfulLens σ Tree) (f : Tree → β × Tree) : Comp C β :=
  Comp.atomic fun s => ((f (v.get s)).1, v.set s (f (v.get s)).2)

/-- An atomic step between two stretches of interference: the state it starts from, what it
returns, and the state it leaves. -/
theorem mem_atomic_rel {β : Type} {R : Set (σ × σ)} {f : σ → β × σ} {a : β}
    {s y : σ} (h : (s, y) ∈ (SetRel.comp R {y | f y.1 = (a, y.2)}).comp R) :
    ∃ n, (s, n) ∈ R ∧ (f n).1 = a ∧ ((f n).2, y) ∈ R := by
  obtain ⟨m, ⟨n, hsn, hnm⟩, hmy⟩ := h
  simp only [Set.mem_ofPred_eq] at hnm
  exact ⟨n, hsn, by rw [hnm], by rw [hnm]; exact hmy⟩

end Steps

/-- A step of the real state between two stretches of interference, in the proofs' state. -/
theorem mem_atomicOn_rel {β : Type} {R : Set (St × St)} {f : Tree → β × Tree} {a : β} {s y : St}
    (h : (s, y) ∈ (SetRel.comp R {y | ((f (realLens.get y.1)).1,
      realLens.set y.1 (f (realLens.get y.1)).2) = (a, y.2)}).comp R) :
    ∃ n, (s, n) ∈ R ∧ (f n.real).1 = a ∧ ({ n with real := (f n.real).2 }, y) ∈ R :=
  mem_atomic_rel (f := fun s : St => ((f s.real).1, { s with real := (f s.real).2 })) h

/-! ## Coarse-grained: one lock for the whole tree

The writers keep to the lock of the whole tree. While the searcher holds it they do nothing,
they never take it for the searcher, they only add keys and never move finished ones, and
whenever the lock is free nothing is half written (`RelyC`). The searcher touches only that lock
(`GuarC`). -/

/-- The whole tree's lock's invariant: the finished keys a search tree, and nothing half written
unless another thread holds the lock. -/
def InvC (s : St) : Prop := Good s ∧ ((∀ i, s.real.glock ≠ some (.writer i)) → AllValid s)

/-- What a thread `o` relies on under the coarse-grained discipline: the others never take or
release its hold on the lock, and while it holds the lock they do nothing. -/
def RelyCo (o : Owner) : Set (St × St) :=
  {x | (x.1.real.glock = some o ↔ x.2.real.glock = some o) ∧
    (x.1.real.glock = some o → x.2 = x.1) ∧
    x.1.ghost ⊆ x.2.ghost ∧ (∀ q, Settled x.1 q → x.2.real.slot q = x.1.real.slot q) ∧
    (InvC x.1 → InvC x.2)}

/-- What the coarse-grained searcher relies on. -/
def RelyC : Set (St × St) := RelyCo .me

/-- What the coarse-grained searcher guarantees: it changes only the whole tree's lock, never
another thread's hold on it, and keeps the invariant. -/
def GuarC : Set (St × St) :=
  {x | x.2.real.slot = x.1.real.slot ∧ x.2.real.lock = x.1.real.lock ∧ x.2.ghost = x.1.ghost ∧
    (∀ i, x.1.real.glock = some (.writer i) ↔ x.2.real.glock = some (.writer i)) ∧
    (InvC x.1 → InvC x.2)}

instance : SetRel.IsRefl RelyC :=
  ⟨fun _ => ⟨Iff.rfl, fun _ => rfl, subset_rfl, fun _ _ => rfl, id⟩⟩

instance : SetRel.IsTrans RelyC :=
  ⟨fun _ _ _ ⟨l₁, e₁, g₁, s₁, i₁⟩ ⟨l₂, e₂, g₂, s₂, i₂⟩ =>
    ⟨l₁.trans l₂, fun h => (e₂ (l₁.mp h)).trans (e₁ h), g₁.trans g₂,
      fun q hq => (s₂ q (settled_of_mono g₁ (s₁ q hq) hq)).trans (s₁ q hq), fun h => i₂ (i₁ h)⟩⟩

instance : SetRel.IsRefl GuarC := ⟨fun _ => ⟨rfl, rfl, rfl, fun _ => Iff.rfl, id⟩⟩

/-- Under the coarse rely, the invariant, not holding the lock, and the keys finished are kept. -/
theorem relyC_pre {s y : St} {G : Set ℕ} (h : (s, y) ∈ RelyC)
    (hs : InvC s ∧ s.real.glock ≠ some .me ∧ G ⊆ s.ghost) :
    InvC y ∧ y.real.glock ≠ some .me ∧ G ⊆ y.ghost :=
  ⟨h.2.2.2.2 hs.1, fun e => hs.2.1 (h.1.mpr e), hs.2.2.trans h.2.2.1⟩

section CoarseProgram

variable {σ : Type} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set σ)] [SyncSteps C σ]
  (v : LawfulLens σ Tree)

/-- Take the whole tree's lock if it is free, in one step (compare-and-swap). -/
noncomputable def tryGLock : Comp C Bool :=
  atomicOn v fun t => if t.glock = none then (true, { t with glock := some .me }) else (false, t)

/-- Spin until the whole tree's lock is taken. -/
noncomputable def lockG : Comp C Unit := do
  repeat
    if ← tryGLock v then break

/-- Release the whole tree's lock. -/
noncomputable def unlockG : Comp C Unit := atomicOn v fun t => ((), { t with glock := none })

/-- Coarse-grained: the naive search, under the lock of the whole tree. -/
noncomputable def coarse (k : ℕ) : Comp C Bool := do
  lockG v
  let r ← naive (fun s => (v.get s).slot) k
  unlockG v
  return r

end CoarseProgram

section Coarse

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set St)] [SyncSteps C St]

theorem lockG_rg (G : Set ℕ) :
    Comp.RGPTriple RelyC GuarC {s | InvC s ∧ s.real.glock ≠ some .me ∧ G ⊆ s.ghost}
      (lockG realLens : Comp C Unit)
      fun _ => {s | s.real.glock = some .me ∧ Good s ∧ AllValid s ∧ G ⊆ s.ghost} := by
  unfold lockG tryGLock atomicOn
  rg_vcgen [fun _ _ => rgp RelyC GuarC
    {x | InvC x.1 ∧ x.1.real.glock ≠ some .me ∧ G ⊆ x.1.ghost →
      x.2.real.glock = some .me ∧ Good x.2 ∧ AllValid x.2 ∧ G ⊆ x.2.ghost}]
  case step =>
    intro s
    refine ⟨fun a y h => ?_, fun y _ => ?_⟩
    · obtain ⟨n, hsn, ha, hny⟩ := mem_atomicOn_rel (f := fun t : Tree =>
        if t.glock = none then (true, { t with glock := some .me }) else (false, t)) h.2
      by_cases hn : n.real.glock = none
      · simp only [hn, ite_true] at ha hny
        subst ha
        refine ⟨fun _ hs => ?_, fun h => absurd rfl h⟩
        obtain ⟨⟨hg, hv⟩, -, hG⟩ := relyC_pre hsn hs
        have hy : y = { n with real := { n.real with glock := some .me } } := hny.2.1 rfl
        rw [hy]
        exact ⟨rfl, hg.congr rfl rfl, hv (by rw [hn]; simp), hG⟩
      · simp only [hn, ite_false] at ha hny
        subst ha
        refine ⟨fun h => absurd h (by simp), fun _ y₁ ⟨_, hc⟩ hs => hc ?_⟩
        exact relyC_pre hny (relyC_pre hsn hs)
    · change (y, { y with real := (if y.real.glock = none then
        (true, { y.real with glock := some .me }) else (false, y.real)).2 }) ∈ GuarC
      by_cases hn : y.real.glock = none
      · simp only [hn, ite_true]
        refine ⟨rfl, rfl, rfl, by simp [hn], fun ⟨hg, hv⟩ =>
          ⟨hg.congr rfl rfl, fun _ => hv (by rw [hn]; simp)⟩⟩
      · simp only [hn, ite_false]
        exact ⟨rfl, rfl, rfl, fun _ => Iff.rfl, id⟩
  case vc =>
    intro s hs y ⟨_, hc⟩
    exact hc hs

/-- The searcher holds the whole tree's lock. -/
def HeldG : Set St := {s | s.real.glock = some .me}

/-- Holding the lock, the coarse protocol is no interference, and changing nothing keeps to it:
so the specification's proof of the naive search runs under the lock unchanged
(`Comp.RGPTriple.restrict`, S10's rule for a critical section). With nothing half written, the
slots are a binary search tree of the finished keys (`ordered_of_valid`), so it answers whether
`k` is finished. -/
theorem naive_locked (k : ℕ) (G : Set ℕ) :
    Comp.RGPTriple RelyC GuarC {s | Good s ∧ AllValid s ∧ s.ghost = G ∧ s ∈ HeldG}
      (naive (fun s => (realLens.get s).slot) k : Comp C Bool)
      fun r => {s | Good s ∧ AllValid s ∧ s.ghost = G ∧ s ∈ HeldG ∧ (r = true ↔ k ∈ G)} := by
  have h := (naive_seq (C := C) (fun s : St => (realLens.get s).slot) k
    {s | Good s ∧ AllValid s ∧ s.ghost = G ∧ s ∈ HeldG}).restrict (S := HeldG)
      (r := RelyC) (g := GuarC) (by intro s hs; exact hs.2.2.2.2)
      (fun x hx h => by rcases hx with hx | hx <;> exact (show x.1 = x.2 from hx) ▸ h)
      (fun x hx (h : x.1.real.glock = some .me) => (hx.2.1 h).symm)
      (fun x hx _ => by
        obtain ⟨a, b⟩ := x
        change a = b at hx
        subst hx
        exact ⟨rfl, rfl, rfl, fun _ => Iff.rfl, id⟩)
  refine Comp.STriple.conseq ?_ (fun _ => le_rfl) (rgp_post h ?_)
  · intro s hs
    exact ⟨(ordered_of_valid hs.1 hs.2.1).1, hs⟩
  · rintro r s ⟨hI, hr⟩
    refine ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2, ?_⟩
    rw [← hI.2.2.1, ← (ordered_of_valid hI.1 hI.2.1).2]
    exact hr

/-- Release the lock and answer. -/
theorem unlockG_ret (k : ℕ) (G : Set ℕ) (r : Bool) :
    Comp.RGPTriple RelyC GuarC
      {s | s.real.glock = some .me ∧ Good s ∧ AllValid s ∧ (r = true → k ∈ s.ghost) ∧
        (r = false → k ∉ G)}
      (do unlockG realLens; return r : Comp C Bool)
      fun r' => {s | InvC s ∧ s.real.glock ≠ some .me ∧ (r' = true → k ∈ s.ghost) ∧
        (r' = false → k ∉ G)} := by
  unfold unlockG atomicOn
  rg_vcgen
  rintro s ⟨hl, hg, hv, hk, hG⟩
  refine ⟨fun a y h => ?_, fun y hy => ?_⟩
  · obtain ⟨n, hsn, -, hny⟩ := mem_atomicOn_rel
      (f := fun t : Tree => ((), { t with glock := none })) h.2
    obtain rfl : n = s := hsn.2.1 hl
    have hi : InvC { n with real := { n.real with glock := none } } :=
      ⟨hg.congr rfl rfl, fun _ => hv⟩
    exact ⟨hny.2.2.2.2 hi, fun e => absurd (hny.1.mpr e) (by simp),
      fun h => hny.2.2.1 (hk h), hG⟩
  · obtain rfl : y = s := hy.2.1 hl
    exact ⟨rfl, rfl, rfl, by simp [hl], fun _ => ⟨hg.congr rfl rfl, fun _ => hv⟩⟩

/-- Coarse-grained search: from the invariant, not holding the lock, with `G` finished, it answers
yes only if `k` is finished at the end, and no only if `k` was not in `G`. -/
theorem coarse_rg (k : ℕ) (G : Set ℕ) :
    Comp.RGPTriple RelyC GuarC {s | InvC s ∧ s.real.glock ≠ some .me ∧ G ⊆ s.ghost}
      (coarse realLens k : Comp C Bool)
      fun r => {s | InvC s ∧ s.real.glock ≠ some .me ∧ (r = true → k ∈ s.ghost) ∧
        (r = false → k ∉ G)} := by
  unfold coarse
  refine (lockG_rg G).bind fun _ => ?_
  -- The keys finished when the lock is taken, `G'`: the critical section is proved for each.
  have hsplit : {s : St | s.real.glock = some .me ∧ Good s ∧ AllValid s ∧ G ⊆ s.ghost} ⊆
      ⋃ G' : {G' : Set ℕ // G ⊆ G'}, {s | Good s ∧ AllValid s ∧ s.ghost = G'.1 ∧ s ∈ HeldG} :=
    fun s hs => Set.mem_iUnion.mpr ⟨⟨s.ghost, hs.2.2.2⟩, hs.2.1, hs.2.2.1, rfl, hs.1⟩
  refine Comp.STriple.conseq hsplit (fun _ => le_rfl)
    (Comp.FTriple.pre_iUnion (F := rgpFamily) fun G' => ?_)
  refine (naive_locked k G'.1).bind fun r => ?_
  refine Comp.STriple.conseq ?_ (fun _ => le_rfl) (unlockG_ret k G r)
  rintro s ⟨hg, hv, hG', hh, hr⟩
  refine ⟨hh, hg, hv, fun h => hG' ▸ hr.mp h, fun h hk => ?_⟩
  have := hr.mpr (G'.2 hk)
  simp_all

end Coarse

/-! ## Fine-grained: hand over hand

The writers keep to the slots' locks. They never take or release a lock of the searcher's, never
change a slot it holds, only add keys and never move finished ones, and nothing is half written
in a slot whose lock they do not hold (`RelyF`). The searcher touches only its own slots' locks
(`GuarF`). -/

/-- The slots' locks' invariant: the finished keys a search tree, and nothing half written in a
slot another thread does not hold. -/
def InvF (s : St) : Prop :=
  Good s ∧ ∀ q, (∀ i, s.real.lock q ≠ some (.writer i)) → s.real.slot q = none ∨ Settled s q

/-- What a thread `o` relies on under the fine-grained discipline: the others never take or
release its locks, nor change a slot it holds. -/
def RelyFo (o : Owner) : Set (St × St) :=
  {x | (∀ q, x.1.real.lock q = some o ↔ x.2.real.lock q = some o) ∧
    (∀ q, x.1.real.lock q = some o → x.2.real.slot q = x.1.real.slot q) ∧
    x.1.ghost ⊆ x.2.ghost ∧ (∀ q, Settled x.1 q → x.2.real.slot q = x.1.real.slot q) ∧
    (InvF x.1 → InvF x.2)}

/-- What the fine-grained searcher relies on. -/
def RelyF : Set (St × St) := RelyFo .me

/-- What the fine-grained searcher guarantees: it changes only locks, never another thread's
hold on one, and keeps the invariant. -/
def GuarF : Set (St × St) :=
  {x | x.2.real.slot = x.1.real.slot ∧ x.2.ghost = x.1.ghost ∧ x.2.real.glock = x.1.real.glock ∧
    (∀ q i, x.1.real.lock q = some (.writer i) ↔ x.2.real.lock q = some (.writer i)) ∧
    (InvF x.1 → InvF x.2)}

instance : SetRel.IsRefl RelyF :=
  ⟨fun _ => ⟨fun _ => Iff.rfl, fun _ _ => rfl, subset_rfl, fun _ _ => rfl, id⟩⟩

instance : SetRel.IsTrans RelyF :=
  ⟨fun _ _ _ ⟨l₁, h₁, g₁, s₁, i₁⟩ ⟨l₂, h₂, g₂, s₂, i₂⟩ =>
    ⟨fun q => (l₁ q).trans (l₂ q), fun q h => (h₂ q ((l₁ q).mp h)).trans (h₁ q h),
      g₁.trans g₂, fun q hq => (s₂ q (settled_of_mono g₁ (s₁ q hq) hq)).trans (s₁ q hq),
      fun h => i₂ (i₁ h)⟩⟩

instance : SetRel.IsRefl GuarF := ⟨fun _ => ⟨rfl, rfl, rfl, fun _ _ => Iff.rfl, id⟩⟩

section FineProgram

variable {σ : Type} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set σ)] [SyncSteps C σ]
  (v : LawfulLens σ Tree)

/-- Take slot `p`'s lock if it is free, in one step (compare-and-swap). -/
noncomputable def tryLockAt (p : Path) : Comp C Bool :=
  atomicOn v fun t => if t.lock p = none then
    (true, { t with lock := Function.update t.lock p (some .me) }) else (false, t)

/-- Spin until slot `p`'s lock is taken. -/
noncomputable def lockAt (p : Path) : Comp C Unit := do
  repeat
    if ← tryLockAt v p then break

/-- Release slot `p`'s lock, if the searcher holds it. -/
noncomputable def unlockAt (p : Path) : Comp C Unit :=
  atomicOn v fun t => ((), if t.lock p = some .me then
    { t with lock := Function.update t.lock p none } else t)

/-- Hand over hand, from the root, holding slot `p`: read it; at the key or an empty slot,
release it and answer; otherwise take the lock of the slot the key lies towards, and only then
release `p` and move there. If that lock is taken, read `p` again and retry: holding `p`, it
reads the same. -/
noncomputable def handOverHand (k : ℕ) : Comp C Bool := do
  let mut p : Path := []
  let mut found := false
  repeat
    let v' ← readSlot (fun s => (v.get s).slot) p
    if v' = none then
      unlockAt v p
      break
    if v' = some k then
      unlockAt v p
      found := true
      break
    let c := p ++ [decide (v'.getD 0 < k)]
    if ← tryLockAt v c then
      unlockAt v p
      p := c
  return found

/-- Fine-grained: take the root's lock, then search hand over hand. -/
noncomputable def fine (k : ℕ) : Comp C Bool := do
  lockAt v []
  handOverHand v k

end FineProgram

/-- The searcher holds exactly slot `p`'s lock. -/
def HoldsOnly (s : St) (p : Path) : Prop :=
  s.real.lock p = some .me ∧ ∀ q, q ≠ p → s.real.lock q ≠ some .me

/-- The searcher holds no lock. -/
def HoldsNone (s : St) : Prop := ∀ q, s.real.lock q ≠ some .me

/-- The hand-over-hand loop's invariant at slot `p`. -/
def PreF (k : ℕ) (G : Set ℕ) (p : Path) (s : St) : Prop :=
  InvF s ∧ HoldsOnly s p ∧ G ⊆ s.ghost ∧ BelowG s k G p

theorem preF_rely {k : ℕ} {G : Set ℕ} {p : Path} {s y : St} (h : PreF k G p s)
    (hr : (s, y) ∈ RelyF) : PreF k G p y :=
  ⟨hr.2.2.2.2 h.1, ⟨(hr.1 p).mp h.2.1.1, fun q hq e => h.2.1.2 q hq ((hr.1 q).mpr e)⟩,
    h.2.2.1.trans hr.2.2.1,
    belowG_stable h.1.1 (hr.2.2.2.2 h.1).1 h.2.2.1 hr.2.2.1 hr.2.2.2.1 h.2.2.2⟩

/-- Where the key lies survives the writers. -/
theorem belowG_rely {k : ℕ} {G : Set ℕ} {p : Path} {s y : St} (hi : InvF s) (hG : G ⊆ s.ghost)
    (hr : (s, y) ∈ RelyF) (hb : BelowG s k G p) : BelowG y k G p :=
  belowG_stable hi.1 (hr.2.2.2.2 hi).1 hG hr.2.2.1 hr.2.2.2.1 hb

/-- Releasing a lock, if held, keeps to the guarantee from anywhere. -/
theorem unlock_guar (p : Path) (s : St) :
    (s, { s with real := if s.real.lock p = some .me then
      { s.real with lock := Function.update s.real.lock p none } else s.real }) ∈ GuarF := by
  by_cases h : s.real.lock p = some .me
  · simp only [h, ite_true]
    refine ⟨rfl, rfl, rfl, fun q _ => ?_, fun ⟨hg, hv⟩ => ⟨hg.congr rfl rfl, fun q hq => ?_⟩⟩
    · by_cases hq : q = p
      · subst hq
        simp [h]
      · simp [Function.update_of_ne hq]
    · by_cases hqp : q = p
      · subst hqp
        exact hv q (by rw [h]; simp)
      · exact hv q (by simpa [Function.update_of_ne hqp] using hq)
  · simp only [h, ite_false]
    exact ⟨rfl, rfl, rfl, fun _ _ => Iff.rfl, id⟩

/-- Where the search ends: the invariant, no lock held, and the answer. -/
def PostF (k : ℕ) (G : Set ℕ) (r : Bool) (s : St) : Prop :=
  InvF s ∧ HoldsNone s ∧ (r = true → k ∈ s.ghost) ∧ (r = false → k ∉ G)

/-- Releasing the only lock held: the invariant, and no lock held. -/
theorem unlock_only {p : Path} {m : St} (hi : InvF m) (hh : HoldsOnly m p) :
    InvF { m with real := { m.real with lock := Function.update m.real.lock p none } } ∧
      HoldsNone { m with real := { m.real with lock := Function.update m.real.lock p none } } := by
  refine ⟨?_, fun q => ?_⟩
  · have := (unlock_guar p m).2.2.2.2 hi
    simpa [hh.1] using this
  · by_cases hq : q = p
    · subst hq
      simp
    · simpa [Function.update_of_ne hq] using hh.2 q hq

/-- Holding slot `p`, the slot holds nothing half written. -/
theorem valid_of_held {s : St} {p : Path} (hi : InvF s) (hp : s.real.lock p = some .me) :
    s.real.slot p = none ∨ Settled s p :=
  hi.2 p (by rw [hp]; simp)

/-- Taking a free lock keeps to the guarantee from anywhere. -/
theorem tryLock_guar (c : Path) (s : St) :
    (s, { s with real := (if s.real.lock c = none then
      (true, { s.real with lock := Function.update s.real.lock c (some .me) })
      else (false, s.real)).2 }) ∈ GuarF := by
  by_cases h : s.real.lock c = none
  · simp only [h, ite_true]
    refine ⟨rfl, rfl, rfl, fun q _ => ?_, fun ⟨hg, hv⟩ => ⟨hg.congr rfl rfl, fun q hq => ?_⟩⟩
    · by_cases hq : q = c
      · subst hq
        simp [h]
      · simp [Function.update_of_ne hq]
    · by_cases hqc : q = c
      · subst hqc
        exact hv q (by rw [h]; simp)
      · exact hv q (by simpa [Function.update_of_ne hqc] using hq)
  · simp only [h, ite_false]
    exact ⟨rfl, rfl, rfl, fun _ _ => Iff.rfl, id⟩

section Fine

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set St)] [SyncSteps C St]

theorem handOverHand_rg (k : ℕ) (G : Set ℕ) :
    Comp.RGPTriple RelyF GuarF {s | InvF s ∧ HoldsOnly s [] ∧ G ⊆ s.ghost}
      (handOverHand realLens k : Comp C Bool) fun r => {s | PostF k G r s} := by
  unfold handOverHand readSlot tryLockAt unlockAt atomicOn
  rg_vcgen [fun b c => rgp RelyF GuarF {x | PreF k G b.1 x.1 ∧ b.2 = false → PostF k G c.2 x.2}]
  case step =>
    intro s
    refine ⟨fun a y hy => ?_, fun _ _ => ⟨rfl, rfl, rfl, fun _ _ => Iff.rfl, id⟩⟩
    obtain ⟨n, hsn, ha, hny⟩ := mem_atomic_rel (f := fun s : St => (s.real.slot b.1, s)) hy.2
    simp only at ha hny
    -- Releasing the slot held, then nothing more: the end.
    have finish {y₁ : St} (r : Bool) (hpre : PreF k G b.1 s)
        (hy₁ : (y, y₁) ∈ (SetRel.comp RelyF {y | ((), { y.1 with real :=
          (if y.1.real.lock b.1 = some .me then
            { y.1.real with lock := Function.update y.1.real.lock b.1 none } else y.1.real) }) =
          ((), y.2)}).comp RelyF)
        (hr : r = true → k ∈ n.ghost) (hf : r = false → k ∉ G) : PostF k G r y₁ := by
      obtain ⟨m, hym, -, hmy₁⟩ := mem_atomicOn_rel (f := fun t : Tree => ((),
        if t.lock b.1 = some .me then { t with lock := Function.update t.lock b.1 none } else t))
        hy₁
      have hm := preF_rely (preF_rely (preF_rely hpre hsn) hny) hym
      simp only [hm.2.1.1, ite_true] at hmy₁
      obtain ⟨hi, hh⟩ := unlock_only hm.1 hm.2.1
      exact ⟨hmy₁.2.2.2.2 hi, fun q e => hh q ((hmy₁.1 q).mpr e),
        fun h => hmy₁.2.2.1 (hym.2.2.1 (hny.2.2.1 (hr h))), hf⟩
    refine ⟨fun hn => ⟨fun _ y₁ hy₁ ⟨hpre, hb⟩ => ?_, fun y₁ _ => unlock_guar b.1 y₁⟩,
      fun hn => ⟨fun hk => ⟨fun _ y₁ hy₁ ⟨hpre, hb⟩ => ?_, fun y₁ _ => unlock_guar b.1 y₁⟩,
        fun hk => ⟨fun a₄ y₁ hy₁ => ?_, fun y₁ _ => tryLock_guar _ y₁⟩⟩⟩
    · -- An empty slot: the key was not inserted.
      have hpn := preF_rely hpre hsn
      refine finish b.2 hpre hy₁.2 (fun h => by simp [hb] at h) fun _ => ?_
      exact not_mem_of_belowG hpn.1.1 hpn.2.2.1 (ha.trans hn) hpn.2.2.2
    · -- The key: inserted.
      have hpn := preF_rely hpre hsn
      have := finish true hpre hy₁.2 (fun _ => ?_) (fun h => by simp at h)
      · simpa [PostF] using this
      rcases valid_of_held hpn.1 hpn.2.1.1 with h | ⟨x, hx, hxg⟩
      · simp_all
      · rw [ha, hk] at hx
        cases hx
        exact hxg
    · -- Another key: take the next slot's lock, if free, and move there; else retry.
      obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.mp hn
      simp only [Option.getD_some]
      have hxk : k ≠ x := fun e => hk (by rw [e])
      obtain ⟨m, hym, ha₄, hmy₁⟩ := mem_atomicOn_rel (f := fun t : Tree =>
        if t.lock (b.1 ++ [decide (x < k)]) = none then
          (true, { t with lock := Function.update t.lock (b.1 ++ [decide (x < k)]) (some .me) })
        else (false, t)) hy₁.2
      by_cases hc : m.real.lock (b.1 ++ [decide (x < k)]) = none
      · simp only [hc, ite_true] at ha₄ hmy₁
        subst ha₄
        refine ⟨fun _ => ⟨fun _ y' hy' c' y₂ ⟨_, hc'⟩ ⟨hpre, hb⟩ => hc' ⟨?_, hb⟩,
          fun _ _ => unlock_guar _ _⟩, fun h => absurd rfl h⟩
        have hpn := preF_rely hpre hsn
        have hval : x ∈ n.ghost := by
          rcases valid_of_held hpn.1 hpn.2.1.1 with h | ⟨x', hx', hxg⟩
          · simp_all
          · rw [ha] at hx'
            cases hx'
            exact hxg
        have hbn := belowG_step hpn.1.1 hpn.2.2.1 ha hval hxk hpn.2.2.2
        have hpm := preF_rely (preF_rely hpn hny) hym
        have hbm : BelowG m k G (b.1 ++ [decide (x < k)]) :=
          belowG_rely (preF_rely hpn hny).1 (preF_rely hpn hny).2.2.1 hym
            (belowG_rely hpn.1 hpn.2.2.1 hny hbn)
        set c := b.1 ++ [decide (x < k)] with hcdef
        have hcp : c ≠ b.1 := fun h => by
          have := congrArg List.length h
          simp [hcdef] at this
        -- Holding both `b.1` and `c`.
        have hi1 : InvF
            { m with real := { m.real with lock := Function.update m.real.lock c (some .me) } } := by
          have := (tryLock_guar c m).2.2.2.2 hpm.1
          simpa [hc] using this
        have hi₁ : InvF y₁ := hmy₁.2.2.2.2 hi1
        have hl₁ : y₁.real.lock b.1 = some .me :=
          (hmy₁.1 b.1).mp (by simpa [Function.update_of_ne hcp.symm] using hpm.2.1.1)
        have hlc₁ : y₁.real.lock c = some .me := (hmy₁.1 c).mp (by simp)
        have hother₁ : ∀ q, q ≠ b.1 → q ≠ c → y₁.real.lock q ≠ some .me := fun q h₁ h₂ e =>
          hpm.2.1.2 q h₁ (by simpa [Function.update_of_ne h₂] using (hmy₁.1 q).mpr e)
        have hG₁ : G ⊆ y₁.ghost := hpm.2.2.1.trans hmy₁.2.2.1
        have hb₁ : BelowG y₁ k G c := belowG_rely hi1 hpm.2.2.1 hmy₁ hbm
        -- Releasing `b.1`.
        obtain ⟨m₂, hym₂, -, hm₂y⟩ := mem_atomicOn_rel (f := fun t : Tree => ((),
          if t.lock b.1 = some .me then { t with lock := Function.update t.lock b.1 none }
          else t)) hy'.2
        have hi₂ := hym₂.2.2.2.2 hi₁
        have hl₂ : m₂.real.lock b.1 = some .me := (hym₂.1 b.1).mp hl₁
        have hlc₂ : m₂.real.lock c = some .me := (hym₂.1 c).mp hlc₁
        have hother₂ : ∀ q, q ≠ b.1 → q ≠ c → m₂.real.lock q ≠ some .me := fun q h₁ h₂ e =>
          hother₁ q h₁ h₂ ((hym₂.1 q).mpr e)
        simp only [hl₂, ite_true] at hm₂y
        have hi₂' : InvF
            { m₂ with real := { m₂.real with lock := Function.update m₂.real.lock b.1 none } } := by
          have := (unlock_guar b.1 m₂).2.2.2.2 hi₂
          simpa [hl₂] using this
        have hb₂ : BelowG m₂ k G c := belowG_rely hi₁ hG₁ hym₂ hb₁
        refine preF_rely ⟨hi₂', ⟨by simpa [Function.update_of_ne hcp] using hlc₂, fun q hq => ?_⟩,
          hG₁.trans hym₂.2.2.1, hb₂⟩ hm₂y
        by_cases h₁ : q = b.1
        · subst h₁
          simp
        · simpa [Function.update_of_ne h₁] using hother₂ q h₁ hq
      · simp only [hc, ite_false] at ha₄ hmy₁
        subst ha₄
        refine ⟨fun h => absurd h (by simp), fun _ c' y₂ ⟨_, hc'⟩ ⟨hpre, hb⟩ => hc' ⟨?_, hb⟩⟩
        exact preF_rely (preF_rely (preF_rely (preF_rely hpre hsn) hny) hym) hmy₁
  case vc =>
    rintro s ⟨hi, hh, hG⟩ b y ⟨_, hc⟩
    exact hc ⟨hi, hh, hG, belowG_root s k G⟩

/-- Taking the root's lock: from holding none, it ends holding only the root's. -/
theorem lockRoot_rg (G : Set ℕ) :
    Comp.RGPTriple RelyF GuarF {s | InvF s ∧ HoldsNone s ∧ G ⊆ s.ghost}
      (lockAt realLens [] : Comp C Unit)
      fun _ => {s | InvF s ∧ HoldsOnly s [] ∧ G ⊆ s.ghost} := by
  unfold lockAt tryLockAt atomicOn
  rg_vcgen [fun _ _ => rgp RelyF GuarF
    {x | InvF x.1 ∧ HoldsNone x.1 ∧ G ⊆ x.1.ghost → InvF x.2 ∧ HoldsOnly x.2 [] ∧ G ⊆ x.2.ghost}]
  case step =>
    intro s
    have pre {s y : St} (h : (s, y) ∈ RelyF) (hs : InvF s ∧ HoldsNone s ∧ G ⊆ s.ghost) :
        InvF y ∧ HoldsNone y ∧ G ⊆ y.ghost :=
      ⟨h.2.2.2.2 hs.1, fun q e => hs.2.1 q ((h.1 q).mpr e), hs.2.2.trans h.2.2.1⟩
    refine ⟨fun a y h => ?_, fun y _ => tryLock_guar [] y⟩
    obtain ⟨n, hsn, ha, hny⟩ := mem_atomicOn_rel (f := fun t : Tree =>
      if t.lock [] = none then (true, { t with lock := Function.update t.lock [] (some .me) })
      else (false, t)) h.2
    by_cases hn : n.real.lock [] = none
    · simp only [hn, ite_true] at ha hny
      subst ha
      refine ⟨fun _ hs => ?_, fun h => absurd rfl h⟩
      obtain ⟨hi, hh, hG⟩ := pre hsn hs
      have hi1 : InvF
          { n with real := { n.real with lock := Function.update n.real.lock [] (some .me) } } := by
        have := (tryLock_guar [] n).2.2.2.2 hi
        simpa [hn] using this
      refine ⟨hny.2.2.2.2 hi1, ⟨(hny.1 []).mp (by simp), fun q hq e => hh q ?_⟩,
        hG.trans hny.2.2.1⟩
      simpa [Function.update_of_ne hq] using (hny.1 q).mpr e
    · simp only [hn, ite_false] at ha hny
      subst ha
      exact ⟨fun h => absurd h (by simp), fun _ y₁ ⟨_, hc⟩ hs => hc (pre hny (pre hsn hs))⟩
  case vc =>
    intro s hs y ⟨_, hc⟩
    exact hc hs

/-- Fine-grained search: from the invariant, holding no lock, with `G` finished, it answers yes
only if `k` is finished at the end, and no only if `k` was not in `G`. -/
theorem fine_rg (k : ℕ) (G : Set ℕ) :
    Comp.RGPTriple RelyF GuarF {s | InvF s ∧ HoldsNone s ∧ G ⊆ s.ghost}
      (fine realLens k : Comp C Bool) fun r => {s | PostF k G r s} := by
  unfold fine
  exact (lockRoot_rg G).bind fun _ => handOverHand_rg k G

end Fine

/-! ## The two, side by side

Both implementations meet the same answer: yes only if the key is finished by the end, no only
if it was not among the keys finished at the start. -/

/-- The answer a search can give beside inserting writers. -/
def Answer (k : ℕ) (G : Set ℕ) (r : Bool) (s : St) : Prop :=
  (r = true → k ∈ s.ghost) ∧ (r = false → k ∉ G)

section SideBySide

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set St)] [SyncSteps C St]

theorem coarse_answer (k : ℕ) (G : Set ℕ) :
    Comp.RGPTriple RelyC GuarC {s | InvC s ∧ s.real.glock ≠ some .me ∧ G ⊆ s.ghost}
      (coarse realLens k : Comp C Bool) fun r => {s | Answer k G r s} :=
  rgp_post (coarse_rg k G) fun _ _ h => h.2.2

theorem fine_answer (k : ℕ) (G : Set ℕ) :
    Comp.RGPTriple RelyF GuarF {s | InvF s ∧ HoldsNone s ∧ G ⊆ s.ghost}
      (fine realLens k : Comp C Bool) fun r => {s | Answer k G r s} :=
  rgp_post (fine_rg k G) fun _ _ h => h.2.2

end SideBySide

/-! ## The real programs

The real programs run on the real state alone: `coarse (wholeLens Tree) k` and
`fine (wholeLens Tree) k`, over `Tree`. Run on the proofs' state instead, with each of their steps
changing the real part as before and keeping the ghost set (`onSt`), they refine the programs the
proofs are about (`map_coarse_le`, `map_fine_le`). So the answers hold of them (`coarse_real`,
`fine_real`): whatever the ghost set the writers' discipline is stated with, the real program's
own steps leave it alone, and it answers as the proofs say.

This holds wherever commands over different states are related along maps of states
(`Presheaf`) and a guarantee distributes over `⨾` (`GuarSeq`), as in the model of runs. The
proof carries the lift through each program, down to its steps (`comp_map_le`).
-/

section Real

universe u

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K] [∀ σ, GuarSeq (K σ) σ]

/-- A step keeps the ghost set. -/
def KeepGhost : Set (St × St) := {x | x.2.ghost = x.1.ghost}

variable (K) in
/-- Run a program over the real state on the proofs' state, each of its steps keeping the ghost
set. -/
noncomputable def onSt : SeqHom (K Tree) (K St) := keep St.real KeepGhost

/-- A step that keeps the ghost set and no part of the real state changes nothing. -/
theorem keepGhost_diag : KeepGhost ∩ relPre St.real (Set.diagonal Tree) ⊆ Set.diagonal St := by
  rintro ⟨⟨t, g⟩, ⟨t', g'⟩⟩ ⟨hg, ht⟩
  change g' = g at hg
  change t = t' at ht
  subst hg ht
  rfl

/-- An atomic step on the real state, run on the proofs' state: the step that changes the real
part alike and keeps the ghost set. -/
theorem map_atomic_le {β : Type} {f : Tree → β × Tree} {f' : St → β × St}
    (hf : ∀ s, f' s = ((f s.real).1, { s with real := (f s.real).2 })) :
    Comp.map (onSt K) (Comp.atomic f) ≤ Comp.atomic f' := by
  refine map_keep_atomic_le _ _ keepGhost_diag fun x hx a h => ?_
  obtain ⟨⟨t, g⟩, ⟨t', g'⟩⟩ := x
  change g' = g at hx
  subst hx
  rw [hf]
  simp only at h ⊢
  rw [h]

theorem map_coarse_le (k : ℕ) :
    Comp.map (onSt K) (coarse (wholeLens Tree) k) ≤ coarse realLens k := by
  unfold coarse lockG tryGLock unlockG
  comp_map_le
  all_goals exact map_atomic_le (K := K) fun _ => rfl

theorem map_fine_le (k : ℕ) :
    Comp.map (onSt K) (fine (wholeLens Tree) k) ≤ fine realLens k := by
  unfold fine lockAt handOverHand tryLockAt unlockAt readSlot
  comp_map_le
  all_goals exact map_atomic_le (K := K) fun _ => rfl

/-- The real coarse-grained search answers as the proofs say. -/
theorem coarse_real (k : ℕ) (G : Set ℕ) :
    Comp.RGPTriple RelyC GuarC {s | InvC s ∧ s.real.glock ≠ some .me ∧ G ⊆ s.ghost}
      (Comp.map (onSt K) (coarse (wholeLens Tree) k)) fun r => {s | Answer k G r s} :=
  (coarse_answer k G).of_le (map_coarse_le k)

/-- The real fine-grained search answers as the proofs say. -/
theorem fine_real (k : ℕ) (G : Set ℕ) :
    Comp.RGPTriple RelyF GuarF {s | InvF s ∧ HoldsNone s ∧ G ⊆ s.ghost}
      (Comp.map (onSt K) (fine (wholeLens Tree) k)) fun r => {s | Answer k G r s} :=
  (fine_answer k G).of_le (map_fine_le k)

/-! ### The ghost hidden

The answers above are stated on the proofs' state. Pushing forward along `St.real` hides the
ghost set from the statement as well (`RGAlgebra.blockCE`). The real program is run on the proofs'
state, its steps keeping the ghost set. It starts where the triple's precondition holds for some
ghost set. Beside it run writers whose steps keep to the rely, the ghost set changing with them,
as a demand rather than an assumption. What is seen of the real state is then the
specification over the real state alone (`realSpec`): each step of the searcher is a guarantee
step seen on the real state, and its answer holds of the real tree at the end (`TreeAnswer`),
beside writers whose steps are rely steps seen on the real state. The ghost set appears only in
describing the writers, because their discipline is about history. -/

instance : Nonempty Tree := ⟨⟨fun _ => none, fun _ => none, none⟩⟩

instance : Nonempty St := ⟨⟨Classical.arbitrary Tree, ∅⟩⟩

theorem real_surjective : Function.Surjective St.real := fun t => ⟨⟨t, ∅⟩, rfl⟩

variable (K) in
/-- A specification over the real state alone: each step is one of `g` seen on the real state,
and on returning `b` the search ends in `T b`. -/
noncomputable def realSpec {β : Type} (g : Set (St × St)) (T : β → Set Tree) : Comp (K Tree) β :=
  Comp.spec fun b => guar (Presheaf.relImg St.real g) ⋒ pspec {x | x.2 ∈ T b}

omit [∀ σ, GuarSeq (K σ) σ] in
/-- **Hiding the ghost set.** A triple over the proofs' state, whose postcondition is a condition
on the real state, makes the real program, ghost set hidden, beside writers keeping to the rely,
refine the specification over the real state alone. -/
theorem hide_ghost {β : Type} {R G : Set (St × St)} {P : Set St} {m : Comp (K St) β}
    {Q : β → Set St} {T : β → Set Tree} (h : Comp.RGPTriple R G P m Q)
    (hQ : ∀ b, Q b ⊆ St.real ⁻¹' T b) :
    ImplementsCE realLens R P m (wholeLens Tree) (Presheaf.relImg St.real R) Set.univ
      (realSpec K G T) := by
  refine ImplementsCE.of_pull St.real rfl fun b => ?_
  have hret : (τ P : K St) ⨾ m.ret b ≤ rgp R G {x | x.2 ∈ Q b} := by
    have h' := (Comp.le_def.mp h).2 b
    refine h'.trans (sup_le le_rfl (iSup_le fun b' => ?_))
    exact (seq_mono_left ((conj_mono le_rfl (pspec_le_chaos _)).trans (conj_chaos _).le) _).trans
      (rgSpec_seq_bot_le_rgp _)
  have hpost : {x : St × St | x.2 ∈ Q b} ⊆ relPre St.real {y | y.2 ∈ T b} :=
    fun x hx => hQ b hx
  have hpullEnv : ∀ E : Set (Tree × Tree),
      Presheaf.pull St.real (envOf K E) = envOf K (relPre St.real E) := fun E => by
    rw [envOf, envOf, Presheaf.pull_iter, Presheaf.pull_atom]
    rfl
  calc (τ P : K St) ⨾ (m.ret b ⋒ envOf K R)
      ≤ (τ P ⨾ m.ret b) ⋒ envOf K R :=
        (test_seq_conj_le _ _ _).trans
          (conj_mono le_rfl ((seq_mono_left (test_le_nil _) _).trans (nil_seq _).le))
    _ ≤ (rgSpec R G ⋒ pspec {x | x.2 ∈ Q b}) ⋒ envOf K R := conj_mono hret le_rfl
    _ = (rgSpec R G ⋒ envOf K R) ⋒ (pspec {x | x.2 ∈ Q b} ⋒ envOf K R) := by
        conv_lhs => rw [← conj_idem (envOf K R)]
        ac_rfl
    _ ≤ guar G ⋒ pspec {x | x.2 ∈ Q b} ⋒ envOf K R := by
        rw [← conj_assoc]
        exact conj_mono (conj_mono (rgSpec_conj_iter_le (by simp) (by simp)) le_rfl) le_rfl
    _ ≤ guar (relPre St.real (Presheaf.relImg St.real G)) ⋒
          pspec (relPre St.real {y | y.2 ∈ T b}) ⋒
          envOf K (relPre St.real (Presheaf.relImg St.real R)) :=
        conj_mono (conj_mono (guar_mono (Presheaf.subset_relPre_relImg _ _)) (pspec_mono hpost))
          (envOf_mono (Presheaf.subset_relPre_relImg _ _))
    _ = Presheaf.pull St.real ((guar (Presheaf.relImg St.real G) ⋒ pspec {y | y.2 ∈ T b}) ⋒
          envOf K (Presheaf.relImg St.real R)) := by
        rw [Presheaf.pull_conj _ real_surjective, Presheaf.pull_conj _ real_surjective,
          Presheaf.pull_guar, Presheaf.pull_pspec, hpullEnv]
    _ ≤ Presheaf.pull St.real
          (τ Set.univ ⨾ ((realSpec K G T).ret b ⋒ envOf K (Presheaf.relImg St.real R))) := by
        refine (Presheaf.pull St.real).map_mono ?_
        rw [show (τ Set.univ : K Tree) = nil from SeqTests.test_top, nil_seq, realSpec,
          Comp.spec_ret]
        exact conj_mono le_sup_left le_rfl

/-- The answer seen on the real state alone: yes only if the key is in the tree at the end, no
only if it was not among the keys `G` finished at the start. -/
def TreeAnswer (k : ℕ) (G : Set ℕ) (r : Bool) : Set Tree :=
  {t | (r = true → k ∈ keys t.slot) ∧ (r = false → k ∉ G)}

/-- **The coarse-grained search, ghost hidden.** The real program, over the slots and locks, beside
writers keeping to the coarse-grained discipline, answers rightly of the real tree. -/
theorem coarse_tree (k : ℕ) (G : Set ℕ) :
    ImplementsCE realLens RelyC {s | InvC s ∧ s.real.glock ≠ some .me ∧ G ⊆ s.ghost}
      (Comp.map (onSt K) (coarse (wholeLens Tree) k)) (wholeLens Tree)
      (Presheaf.relImg St.real RelyC) Set.univ (realSpec K GuarC (TreeAnswer k G)) :=
  hide_ghost ((coarse_rg k G).of_le (map_coarse_le k)) fun _ _ hs =>
    ⟨fun hr => hs.1.1.complete k (hs.2.2.1 hr), hs.2.2.2⟩

/-- **The fine-grained search, ghost hidden.** -/
theorem fine_tree (k : ℕ) (G : Set ℕ) :
    ImplementsCE realLens RelyF {s | InvF s ∧ HoldsNone s ∧ G ⊆ s.ghost}
      (Comp.map (onSt K) (fine (wholeLens Tree) k)) (wholeLens Tree)
      (Presheaf.relImg St.real RelyF) Set.univ (realSpec K GuarF (TreeAnswer k G)) :=
  hide_ghost ((fine_rg k G).of_le (map_fine_le k)) fun _ _ hs =>
    ⟨fun hr => hs.1.1.complete k (hs.2.2.1 hr), hs.2.2.2⟩

/-- In the model of runs. -/
example (k : ℕ) (G : Set ℕ) :=
  coarse_real (K := fun σ => Obs.Cmd (Obs.Flagged.fails (Obs.Runs σ Obs.Agent))) k G

example (k : ℕ) (G : Set ℕ) :=
  fine_tree (K := fun σ => Obs.Cmd (Obs.Flagged.fails (Obs.Runs σ Obs.Agent))) k G

end Real

end Showcase.TreeSearch
