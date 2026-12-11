import RGAlgebra
import SepRG

/-!
# 11. Searching a binary search tree, under one lock and hand over hand

A binary search tree is searched while other threads insert keys into it. The specification is
the naive sequential search; it is refined by two concurrent implementations that use locks.

* **The tree** is stored by position: a slot for each path of left and right turns from the
  root, holding a key or nothing, and a lock for each slot. There is also one lock for the whole
  tree, and a ghost set of the keys inserted so far.
* **The specification.** The naive search walks down from the root, comparing, until it finds the
  key or an empty slot. With no interference it says exactly whether the key has been inserted
  (`naive_seq`). Beside inserting threads, a search can say only this much: if it answers yes,
  the key is in the tree at the end; if no, it was not in the tree at the start.
* **The writers** are the environment, given as a rely for each locking discipline (`RelyC`,
  `RelyF`): they never take or release the searcher's locks, never change what the searcher
  holds, only add keys and never move one once inserted, and keep the tree a binary search tree
  of the inserted keys. Where they hold a lock they may leave a key half written, one not yet
  inserted: a search that read it unlocked could answer yes for a key never inserted. The
  searcher, in turn, changes only its own locks (`GuarC`, `GuarF`).
* **Coarse-grained.** Take the lock of the whole tree, run the naive search, release
  (`coarse_rg`). While the searcher holds the lock the writers do nothing, so the naive search's
  sequential proof is reused unchanged, under S10's rule for a critical section
  (`Comp.RGPTriple.restrict`).
* **Fine-grained.** Hand over hand: hold the lock of the slot being looked at, take the lock of
  the next before releasing it (`fine_rg`). Writers may work elsewhere in the tree all the
  while. The loop's invariant: the key, if it was inserted at the start, lies below the slot
  held, and it stays there, as inserted keys never move.

Both are partial correctness (`Comp.RGPTriple`): a writer may hold a lock forever, and then the
search waits forever. Both meet the same answer (`Answer`, `coarse_answer`, `fine_answer`); they
differ in the locks they hold and the discipline they assume of the writers.

Reading the statements: `Comp.RGPTriple r g P m Q` says that from a state in `P`, under rely `r`,
`m` keeps to guarantee `g`, and if it ends with result `b`, it ends in `Q b` (S10).
-/

namespace Showcase.TreeSearch

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra SepRG SepAlg Optics

/-! ### The tree -/

/-- Who holds a lock: the searcher, or another thread. -/
inductive Owner
  | me
  | other
  deriving DecidableEq

/-- Where a slot is: the turns from the root, `false` to the left and `true` to the right. -/
abbrev Path := List Bool

/-- The shared state. -/
structure Tree where
  /-- The key in each slot, if any. -/
  slot : Path → Option ℕ
  /-- The lock of each slot. -/
  lock : Path → Option Owner
  /-- The lock of the whole tree. -/
  glock : Option Owner
  /-- The keys inserted so far: ghost state. -/
  ghost : Set ℕ

/-- Slot `p` holds an inserted key. -/
def Settled (s : Tree) (p : Path) : Prop := ∃ x, s.slot p = some x ∧ x ∈ s.ghost

/-- The inserted keys form a binary search tree: every inserted key is in a slot, the slot above
an inserted key holds one, and the keys below a slot are smaller to its left and larger to its
right. -/
structure Good (s : Tree) : Prop where
  complete : ∀ k ∈ s.ghost, ∃ q, s.slot q = some k
  parent : ∀ p d, Settled s (p ++ [d]) → Settled s p
  order : ∀ p d r x y, s.slot p = some x → x ∈ s.ghost → s.slot (p ++ d :: r) = some y →
    y ∈ s.ghost → if d then x < y else y < x

/-- Every slot is empty or holds an inserted key: nothing is half written. -/
def AllValid (s : Tree) : Prop := ∀ q, s.slot q = none ∨ Settled s q

/-! ### Facts about search trees -/

/-- Being a search tree is about the slots and the inserted keys alone, not the locks. -/
theorem Good.congr {s t : Tree} (h : Good s) (hs : t.slot = s.slot) (hg : t.ghost = s.ghost) :
    Good t := by
  cases s
  cases t
  simp only at hs hg
  subst hs hg
  exact ⟨h.complete, h.parent, h.order⟩

theorem Good.settled_of_prefix {s : Tree} (h : Good s) (p : Path) :
    ∀ t, Settled s (p ++ t) → Settled s p := by
  intro t
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t d ih =>
    intro hs
    exact ih (h.parent _ d (by rwa [← List.append_assoc] at hs))

/-- An inserted key is in one slot only. -/
theorem Good.unique {s : Tree} (h : Good s) {k : ℕ} (hk : k ∈ s.ghost) :
    ∀ q a q', s.slot (a ++ q) = some k → s.slot (a ++ q') = some k → q = q' := by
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

/-! ### The search's invariant

`Below s k G p`: if `k` was inserted by the time `G` was taken, it lies at or below slot `p`. -/

/-- The key `k`, if in `G`, is at or below slot `p`. -/
def Below (s : Tree) (k : ℕ) (G : Set ℕ) (p : Path) : Prop :=
  ∀ q, s.slot q = some k → k ∈ G → p <+: q

theorem below_root (s : Tree) (k : ℕ) (G : Set ℕ) : Below s k G [] :=
  fun _ _ _ => List.nil_prefix

/-- Past a slot holding another key, the search turns the way the key lies. -/
theorem below_step {s : Tree} {k x : ℕ} {G : Set ℕ} {p : Path} (h : Good s) (hG : G ⊆ s.ghost)
    (hp : s.slot p = some x) (hx : x ∈ s.ghost) (hne : k ≠ x) (hb : Below s k G p) :
    Below s k G (p ++ [decide (x < k)]) := by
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

/-- At an empty slot, the key was not inserted. -/
theorem not_mem_of_below {s : Tree} {k : ℕ} {G : Set ℕ} {p : Path} (h : Good s)
    (hG : G ⊆ s.ghost) (hp : s.slot p = none) (hb : Below s k G p) : k ∉ G := by
  intro hk
  obtain ⟨q, hq⟩ := h.complete k (hG hk)
  obtain ⟨t, rfl⟩ := hb q hq hk
  obtain ⟨_, hx, -⟩ := h.settled_of_prefix p t ⟨k, hq, hG hk⟩
  simp_all

/-- Inserted keys never move, so where the key lies stays true as keys are inserted. -/
theorem below_stable {s t : Tree} {k : ℕ} {G : Set ℕ} {p : Path} (hs : Good s) (ht : Good t)
    (hG : G ⊆ s.ghost) (hgh : s.ghost ⊆ t.ghost) (hstay : ∀ q, Settled s q → t.slot q = s.slot q)
    (hb : Below s k G p) : Below t k G p := by
  intro q hq hk
  obtain ⟨q₀, hq₀⟩ := hs.complete k (hG hk)
  have ht₀ : t.slot q₀ = some k := (hstay q₀ ⟨k, hq₀, hG hk⟩).trans hq₀
  have := ht.unique (hgh (hG hk)) q [] q₀ (by simpa using hq) (by simpa using ht₀)
  subst this
  exact hb q hq₀ hk

/-! ### The programs -/

section Programs

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set Tree)] [SyncSteps C Tree]

/-- Read slot `p`, in one step. -/
noncomputable def readSlot (p : Path) : Comp C (Option ℕ) := Comp.atomic fun s => (s.slot p, s)

/-- The naive search: walk down from the root, comparing, until the key or an empty slot. -/
noncomputable def naive (k : ℕ) : Comp C Bool := do
  let mut p : Path := []
  let mut found := false
  repeat
    let v ← readSlot p
    if v = none then break
    if v = some k then
      found := true
      break
    p := p ++ [decide (v.getD 0 < k)]
  return found

end Programs

/-! ## The specification: the naive search, with no interference -/

section Naive

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set Tree)] [SyncSteps C Tree]

/-- With no interference, nothing changes. -/
theorem eq_of_rtc_diag {s y : Tree} (h : (s, y) ∈ relRTC (Set.diagonal Tree ∪ Set.diagonal Tree)) :
    y = s :=
  (relRTC_subset (t := Set.diagonal Tree) (Set.union_subset subset_rfl subset_rfl) h).symm

/-- Reading a slot, with no interference: the value read is the slot's, and nothing changes. -/
theorem read_diag {s y : Tree} {p : Path} {a : Option ℕ}
    (h : (s, y) ∈ (SetRel.comp (Set.diagonal Tree) {y | (y.1.slot p, y.1) = (a, y.2)}).comp
      (Set.diagonal Tree)) : a = s.slot p ∧ y = s := by
  obtain ⟨m, ⟨n, hsn, hnm⟩, hmy⟩ := h
  change s = n at hsn
  change m = y at hmy
  subst hsn hmy
  simp only [Set.mem_ofPred_eq, Prod.mk.injEq] at hnm
  exact ⟨hnm.1.symm, hnm.2.symm⟩

/-- The naive search, with no interference: from a search tree of the keys `G` with nothing half
written, it answers whether `k` is in `G`. Nothing changes, so anything else true of the state,
`I`, stays true. -/
theorem naive_seq (k : ℕ) (G : Set ℕ) (I : Set Tree) :
    Comp.RGPTriple (Set.diagonal Tree) (Set.diagonal Tree)
      {s | Good s ∧ AllValid s ∧ s.ghost = G ∧ s ∈ I} (naive k : Comp C Bool)
      fun r => {s | Good s ∧ AllValid s ∧ s.ghost = G ∧ s ∈ I ∧ (r = true ↔ k ∈ G)} := by
  unfold naive readSlot
  rg_vcgen [fun b c => rgp (Set.diagonal Tree) (Set.diagonal Tree)
    {x | Good x.1 ∧ AllValid x.1 ∧ x.1.ghost = G ∧ x.1 ∈ I ∧ Below x.1 k G b.1 ∧ b.2 = false →
      Good x.2 ∧ AllValid x.2 ∧ x.2.ghost = G ∧ x.2 ∈ I ∧ (c.2 = true ↔ k ∈ G)}]
  case step =>
    intro s
    refine ⟨fun a y ⟨_, hr⟩ => ?_, fun _ _ => rfl⟩
    obtain ⟨rfl, rfl⟩ := read_diag hr
    refine ⟨?_, fun hn => ⟨?_, ?_⟩⟩
    · rintro hn ⟨hg, hv, hG, hI, hb, hf⟩
      refine ⟨hg, hv, hG, hI, ?_⟩
      rw [hf]
      simp only [Bool.false_eq_true, false_iff]
      exact not_mem_of_below hg hG.ge hn hb
    · rintro hk ⟨hg, hv, hG, hI, -, -⟩
      refine ⟨hg, hv, hG, hI, ?_⟩
      rcases hv b.1 with h | ⟨x, hx, hxg⟩
      · exact absurd h hn
      · rw [hk] at hx
        cases hx
        simpa [← hG] using hxg
    · rintro hk c y ⟨hy, hc⟩ ⟨hg, hv, hG, hI, hb, hf⟩
      obtain rfl := eq_of_rtc_diag hy
      rcases hv b.1 with h | ⟨x, hx, hxg⟩
      · exact absurd h hn
      rw [hx] at hk
      rw [hx, Option.getD_some] at hc
      exact hc ⟨hg, hv, hG, hI, below_step hg hG.ge hx hxg (fun e => hk (by rw [e])) hb, hf⟩
  case vc =>
    rintro s ⟨hg, hv, hG, hI⟩ b y ⟨hy, hc⟩
    obtain rfl := eq_of_rtc_diag hy
    exact hc ⟨hg, hv, hG, hI, below_root _ k G⟩

end Naive

/-! ## Coarse-grained: one lock for the whole tree

The writers keep to the lock of the whole tree. While the searcher holds it they do nothing,
they never take it for the searcher, they only add keys and never move them, and whenever the
lock is free nothing is half written (`RelyC`). The searcher touches only that lock (`GuarC`). -/

/-- The whole tree's lock's invariant: a search tree, and nothing half written unless another
thread holds the lock. -/
def InvC (s : Tree) : Prop := Good s ∧ (s.glock ≠ some .other → AllValid s)

/-- What the coarse-grained searcher relies on. -/
def RelyC : Set (Tree × Tree) :=
  {x | (x.1.glock = some .me ↔ x.2.glock = some .me) ∧ (x.1.glock = some .me → x.2 = x.1) ∧
    x.1.ghost ⊆ x.2.ghost ∧ (∀ q, Settled x.1 q → x.2.slot q = x.1.slot q) ∧
    (InvC x.1 → InvC x.2)}

/-- What the coarse-grained searcher guarantees: it changes only the whole tree's lock, never
another thread's hold on it, and keeps the invariant. -/
def GuarC : Set (Tree × Tree) :=
  {x | x.2.slot = x.1.slot ∧ x.2.lock = x.1.lock ∧ x.2.ghost = x.1.ghost ∧
    (x.1.glock = some .other ↔ x.2.glock = some .other) ∧ (InvC x.1 → InvC x.2)}

theorem settled_of_mono {s t : Tree} {q : Path} (hgh : s.ghost ⊆ t.ghost)
    (hq : t.slot q = s.slot q) (h : Settled s q) : Settled t q :=
  let ⟨x, hx, hxg⟩ := h
  ⟨x, hq.trans hx, hgh hxg⟩

instance : SetRel.IsRefl RelyC :=
  ⟨fun _ => ⟨Iff.rfl, fun _ => rfl, subset_rfl, fun _ _ => rfl, id⟩⟩

instance : SetRel.IsTrans RelyC :=
  ⟨fun _ _ _ ⟨l₁, e₁, g₁, s₁, i₁⟩ ⟨l₂, e₂, g₂, s₂, i₂⟩ =>
    ⟨l₁.trans l₂, fun h => (e₂ (l₁.mp h)).trans (e₁ h), g₁.trans g₂,
      fun q hq => (s₂ q (settled_of_mono g₁ (s₁ q hq) hq)).trans (s₁ q hq), fun h => i₂ (i₁ h)⟩⟩

instance : SetRel.IsRefl GuarC := ⟨fun _ => ⟨rfl, rfl, rfl, Iff.rfl, id⟩⟩

/-- An atomic step between two stretches of interference: the state it starts from, what it
returns, and the state it leaves. -/
theorem mem_atomic_rel {β : Type} {R : Set (Tree × Tree)} {f : Tree → β × Tree} {a : β}
    {s y : Tree} (h : (s, y) ∈ (SetRel.comp R {y | f y.1 = (a, y.2)}).comp R) :
    ∃ n, (s, n) ∈ R ∧ (f n).1 = a ∧ ((f n).2, y) ∈ R := by
  obtain ⟨m, ⟨n, hsn, hnm⟩, hmy⟩ := h
  simp only [Set.mem_ofPred_eq] at hnm
  exact ⟨n, hsn, by rw [hnm], by rw [hnm]; exact hmy⟩

/-- Under the coarse rely, the invariant, not holding the lock, and the keys inserted are kept. -/
theorem relyC_pre {s y : Tree} {G : Set ℕ} (h : (s, y) ∈ RelyC)
    (hs : InvC s ∧ s.glock ≠ some .me ∧ G ⊆ s.ghost) :
    InvC y ∧ y.glock ≠ some .me ∧ G ⊆ y.ghost :=
  ⟨h.2.2.2.2 hs.1, fun e => hs.2.1 (h.1.mpr e), hs.2.2.trans h.2.2.1⟩

section Coarse

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set Tree)] [SyncSteps C Tree]

/-- Take the whole tree's lock if it is free, in one step (compare-and-swap). -/
noncomputable def tryGLock : Comp C Bool :=
  Comp.atomic fun s => if s.glock = none then (true, { s with glock := some .me }) else (false, s)

/-- Spin until the whole tree's lock is taken. -/
noncomputable def lockG : Comp C Unit := do
  repeat
    if ← tryGLock then break

/-- Release the whole tree's lock. -/
noncomputable def unlockG : Comp C Unit := Comp.atomic fun s => ((), { s with glock := none })

/-- Coarse-grained: the naive search, under the lock of the whole tree. -/
noncomputable def coarse (k : ℕ) : Comp C Bool := do
  lockG
  let r ← naive k
  unlockG
  return r

theorem lockG_rg (G : Set ℕ) :
    Comp.RGPTriple RelyC GuarC {s | InvC s ∧ s.glock ≠ some .me ∧ G ⊆ s.ghost} (lockG : Comp C Unit)
      fun _ => {s | s.glock = some .me ∧ Good s ∧ AllValid s ∧ G ⊆ s.ghost} := by
  unfold lockG tryGLock
  rg_vcgen [fun _ _ => rgp RelyC GuarC
    {x | InvC x.1 ∧ x.1.glock ≠ some .me ∧ G ⊆ x.1.ghost →
      x.2.glock = some .me ∧ Good x.2 ∧ AllValid x.2 ∧ G ⊆ x.2.ghost}]
  case step =>
    intro s
    refine ⟨fun a y h => ?_, fun y _ => ?_⟩
    · obtain ⟨n, hsn, ha, hny⟩ := mem_atomic_rel (f := fun s : Tree =>
        if s.glock = none then (true, { s with glock := some .me }) else (false, s)) h.2
      by_cases hn : n.glock = none
      · simp only [hn, ite_true] at ha hny
        subst ha
        refine ⟨fun _ hs => ?_, fun h => absurd rfl h⟩
        obtain ⟨⟨hg, hv⟩, -, hG⟩ := relyC_pre hsn hs
        have hy : y = { n with glock := some .me } := hny.2.1 rfl
        rw [hy]
        exact ⟨rfl, hg.congr rfl rfl, hv (by rw [hn]; simp), hG⟩
      · simp only [hn, ite_false] at ha hny
        subst ha
        refine ⟨fun h => absurd h (by simp), fun _ y₁ ⟨_, hc⟩ hs => hc ?_⟩
        exact relyC_pre hny (relyC_pre hsn hs)
    · by_cases hn : y.glock = none
      · simp only [hn, ite_true]
        refine ⟨rfl, rfl, rfl, by simp [hn], fun ⟨hg, hv⟩ =>
          ⟨hg.congr rfl rfl, fun _ => hv (by rw [hn]; simp)⟩⟩
      · simp only [hn, ite_false]
        exact ⟨rfl, rfl, rfl, Iff.rfl, id⟩
  case vc =>
    intro s hs y ⟨_, hc⟩
    exact hc hs

/-- The searcher holds the whole tree's lock. -/
def HeldG : Set Tree := {s | s.glock = some .me}

/-- Holding the lock, the coarse protocol is no interference, and changing nothing keeps to it:
so the naive search, proved with no interference, runs under the lock unchanged
(`Comp.RGPTriple.restrict`, S10's rule for a critical section). -/
theorem naive_locked (k : ℕ) (G : Set ℕ) :
    Comp.RGPTriple RelyC GuarC {s | Good s ∧ AllValid s ∧ s.ghost = G ∧ s ∈ HeldG}
      (naive k : Comp C Bool)
      fun r => {s | Good s ∧ AllValid s ∧ s.ghost = G ∧ s ∈ HeldG ∧ (r = true ↔ k ∈ G)} :=
  (naive_seq k G HeldG).restrict (S := HeldG) (fun _ h => h.2.2.2)
    (fun x hx h => by rcases hx with hx | hx <;> exact (show x.1 = x.2 from hx) ▸ h)
    (fun x hx (h : x.1.glock = some .me) => (hx.2.1 h).symm)
    (fun x hx _ => by
      obtain ⟨a, b⟩ := x
      change a = b at hx
      subst hx
      exact ⟨rfl, rfl, rfl, Iff.rfl, id⟩)

/-- Release the lock and answer. -/
theorem unlockG_ret (k : ℕ) (G : Set ℕ) (r : Bool) :
    Comp.RGPTriple RelyC GuarC
      {s | s.glock = some .me ∧ Good s ∧ AllValid s ∧ (r = true → k ∈ s.ghost) ∧
        (r = false → k ∉ G)}
      (do unlockG; return r : Comp C Bool)
      fun r' => {s | InvC s ∧ s.glock ≠ some .me ∧ (r' = true → k ∈ s.ghost) ∧
        (r' = false → k ∉ G)} := by
  unfold unlockG
  rg_vcgen
  rintro s ⟨hl, hg, hv, hk, hG⟩
  refine ⟨fun a y h => ?_, fun y hy => ?_⟩
  · obtain ⟨n, hsn, -, hny⟩ := mem_atomic_rel
      (f := fun s : Tree => ((), { s with glock := none })) h.2
    obtain rfl : n = s := hsn.2.1 hl
    have hi : InvC { n with glock := none } := ⟨hg.congr rfl rfl, fun _ => hv⟩
    exact ⟨hny.2.2.2.2 hi, fun e => absurd (hny.1.mpr e) (by simp),
      fun h => hny.2.2.1 (hk h), hG⟩
  · obtain rfl : y = s := hy.2.1 hl
    exact ⟨rfl, rfl, rfl, by simp [hl], fun _ => ⟨hg.congr rfl rfl, fun _ => hv⟩⟩

/-- Coarse-grained search: from the invariant, not holding the lock, with `G` inserted, it answers
yes only if `k` is inserted at the end, and no only if `k` was not in `G`. -/
theorem coarse_rg (k : ℕ) (G : Set ℕ) :
    Comp.RGPTriple RelyC GuarC {s | InvC s ∧ s.glock ≠ some .me ∧ G ⊆ s.ghost}
      (coarse k : Comp C Bool)
      fun r => {s | InvC s ∧ s.glock ≠ some .me ∧ (r = true → k ∈ s.ghost) ∧
        (r = false → k ∉ G)} := by
  unfold coarse
  refine (lockG_rg G).bind fun _ => ?_
  -- The keys inserted when the lock is taken, `G'`: the critical section is proved for each.
  have hsplit : {s : Tree | s.glock = some .me ∧ Good s ∧ AllValid s ∧ G ⊆ s.ghost} ⊆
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
change a slot it holds, only add keys and never move them, and nothing is half written in a slot
whose lock they do not hold (`RelyF`). The searcher touches only its own slots' locks (`GuarF`). -/

/-- The slots' locks' invariant: a search tree, and nothing half written in a slot another thread
does not hold. -/
def InvF (s : Tree) : Prop :=
  Good s ∧ ∀ q, s.lock q ≠ some .other → s.slot q = none ∨ Settled s q

/-- What the fine-grained searcher relies on. -/
def RelyF : Set (Tree × Tree) :=
  {x | (∀ q, x.1.lock q = some .me ↔ x.2.lock q = some .me) ∧
    (∀ q, x.1.lock q = some .me → x.2.slot q = x.1.slot q) ∧
    x.1.ghost ⊆ x.2.ghost ∧ (∀ q, Settled x.1 q → x.2.slot q = x.1.slot q) ∧
    (InvF x.1 → InvF x.2)}

/-- What the fine-grained searcher guarantees: it changes only locks, never another thread's
hold on one, and keeps the invariant. -/
def GuarF : Set (Tree × Tree) :=
  {x | x.2.slot = x.1.slot ∧ x.2.ghost = x.1.ghost ∧ x.2.glock = x.1.glock ∧
    (∀ q, x.1.lock q = some .other ↔ x.2.lock q = some .other) ∧ (InvF x.1 → InvF x.2)}

instance : SetRel.IsRefl RelyF :=
  ⟨fun _ => ⟨fun _ => Iff.rfl, fun _ _ => rfl, subset_rfl, fun _ _ => rfl, id⟩⟩

instance : SetRel.IsTrans RelyF :=
  ⟨fun _ _ _ ⟨l₁, h₁, g₁, s₁, i₁⟩ ⟨l₂, h₂, g₂, s₂, i₂⟩ =>
    ⟨fun q => (l₁ q).trans (l₂ q), fun q h => (h₂ q ((l₁ q).mp h)).trans (h₁ q h),
      g₁.trans g₂, fun q hq => (s₂ q (settled_of_mono g₁ (s₁ q hq) hq)).trans (s₁ q hq),
      fun h => i₂ (i₁ h)⟩⟩

instance : SetRel.IsRefl GuarF := ⟨fun _ => ⟨rfl, rfl, rfl, fun _ => Iff.rfl, id⟩⟩

section Fine

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set Tree)] [SyncSteps C Tree]

/-- Take slot `p`'s lock if it is free, in one step (compare-and-swap). -/
noncomputable def tryLockAt (p : Path) : Comp C Bool :=
  Comp.atomic fun s => if s.lock p = none then
    (true, { s with lock := Function.update s.lock p (some .me) }) else (false, s)

/-- Spin until slot `p`'s lock is taken. -/
noncomputable def lockAt (p : Path) : Comp C Unit := do
  repeat
    if ← tryLockAt p then break

/-- Release slot `p`'s lock, if the searcher holds it. -/
noncomputable def unlockAt (p : Path) : Comp C Unit :=
  Comp.atomic fun s => ((), if s.lock p = some .me then
    { s with lock := Function.update s.lock p none } else s)

/-- Hand over hand, from the root, holding slot `p`: read it; at the key or an empty slot,
release it and answer; otherwise take the lock of the slot the key lies towards, and only then
release `p` and move there. If that lock is taken, read `p` again and retry: holding `p`, it
reads the same. -/
noncomputable def handOverHand (k : ℕ) : Comp C Bool := do
  let mut p : Path := []
  let mut found := false
  repeat
    let v ← readSlot p
    if v = none then
      unlockAt p
      break
    if v = some k then
      unlockAt p
      found := true
      break
    let c := p ++ [decide (v.getD 0 < k)]
    if ← tryLockAt c then
      unlockAt p
      p := c
  return found

/-- Fine-grained: take the root's lock, then search hand over hand. -/
noncomputable def fine (k : ℕ) : Comp C Bool := do
  lockAt []
  handOverHand k


/-- The searcher holds exactly slot `p`'s lock. -/
def HoldsOnly (s : Tree) (p : Path) : Prop :=
  s.lock p = some .me ∧ ∀ q, q ≠ p → s.lock q ≠ some .me

/-- The searcher holds no lock. -/
def HoldsNone (s : Tree) : Prop := ∀ q, s.lock q ≠ some .me

/-- The hand-over-hand loop's invariant at slot `p`. -/
def PreF (k : ℕ) (G : Set ℕ) (p : Path) (s : Tree) : Prop :=
  InvF s ∧ HoldsOnly s p ∧ G ⊆ s.ghost ∧ Below s k G p

theorem preF_rely {k : ℕ} {G : Set ℕ} {p : Path} {s y : Tree} (h : PreF k G p s)
    (hr : (s, y) ∈ RelyF) : PreF k G p y :=
  ⟨hr.2.2.2.2 h.1, ⟨(hr.1 p).mp h.2.1.1, fun q hq e => h.2.1.2 q hq ((hr.1 q).mpr e)⟩,
    h.2.2.1.trans hr.2.2.1,
    below_stable h.1.1 (hr.2.2.2.2 h.1).1 h.2.2.1 hr.2.2.1 hr.2.2.2.1 h.2.2.2⟩

/-- Where the key lies survives the writers. -/
theorem below_rely {k : ℕ} {G : Set ℕ} {p : Path} {s y : Tree} (hi : InvF s) (hG : G ⊆ s.ghost)
    (hr : (s, y) ∈ RelyF) (hb : Below s k G p) : Below y k G p :=
  below_stable hi.1 (hr.2.2.2.2 hi).1 hG hr.2.2.1 hr.2.2.2.1 hb

/-- Releasing a lock, if held, keeps to the guarantee from anywhere. -/
theorem unlock_guar (p : Path) (s : Tree) :
    (s, if s.lock p = some .me then { s with lock := Function.update s.lock p none } else s) ∈
      GuarF := by
  by_cases h : s.lock p = some .me
  · simp only [h, ite_true]
    refine ⟨rfl, rfl, rfl, fun q => ?_, fun ⟨hg, hv⟩ => ⟨hg.congr rfl rfl, fun q hq => ?_⟩⟩
    · by_cases hq : q = p
      · subst hq
        simp [h]
      · simp [Function.update_of_ne hq]
    · by_cases hqp : q = p
      · subst hqp
        exact hv q (by rw [h]; simp)
      · exact hv q (by simpa [Function.update_of_ne hqp] using hq)
  · simp only [h, ite_false]
    exact ⟨rfl, rfl, rfl, fun _ => Iff.rfl, id⟩

/-- Where the search ends: the invariant, no lock held, and the answer. -/
def PostF (k : ℕ) (G : Set ℕ) (r : Bool) (s : Tree) : Prop :=
  InvF s ∧ HoldsNone s ∧ (r = true → k ∈ s.ghost) ∧ (r = false → k ∉ G)

/-- Releasing the only lock held: the invariant, and no lock held. -/
theorem unlock_only {p : Path} {m : Tree} (hi : InvF m) (hh : HoldsOnly m p) :
    InvF { m with lock := Function.update m.lock p none } ∧
      HoldsNone { m with lock := Function.update m.lock p none } := by
  refine ⟨?_, fun q => ?_⟩
  · have := (unlock_guar p m).2.2.2.2 hi
    simpa [hh.1] using this
  · by_cases hq : q = p
    · subst hq
      simp
    · simpa [Function.update_of_ne hq] using hh.2 q hq

/-- Holding slot `p`, the slot holds nothing half written. -/
theorem valid_of_held {s : Tree} {p : Path} (hi : InvF s) (hp : s.lock p = some .me) :
    s.slot p = none ∨ Settled s p :=
  hi.2 p (by rw [hp]; simp)

/-- Taking a free lock keeps to the guarantee from anywhere. -/
theorem tryLock_guar (c : Path) (s : Tree) :
    (s, (if s.lock c = none then
      (true, { s with lock := Function.update s.lock c (some .me) }) else (false, s)).2) ∈
        GuarF := by
  by_cases h : s.lock c = none
  · simp only [h, ite_true]
    refine ⟨rfl, rfl, rfl, fun q => ?_, fun ⟨hg, hv⟩ => ⟨hg.congr rfl rfl, fun q hq => ?_⟩⟩
    · by_cases hq : q = c
      · subst hq
        simp [h]
      · simp [Function.update_of_ne hq]
    · by_cases hqc : q = c
      · subst hqc
        exact hv q (by rw [h]; simp)
      · exact hv q (by simpa [Function.update_of_ne hqc] using hq)
  · simp only [h, ite_false]
    exact ⟨rfl, rfl, rfl, fun _ => Iff.rfl, id⟩

theorem handOverHand_rg (k : ℕ) (G : Set ℕ) :
    Comp.RGPTriple RelyF GuarF {s | InvF s ∧ HoldsOnly s [] ∧ G ⊆ s.ghost}
      (handOverHand k : Comp C Bool) fun r => {s | PostF k G r s} := by
  unfold handOverHand readSlot tryLockAt unlockAt
  rg_vcgen [fun b c => rgp RelyF GuarF {x | PreF k G b.1 x.1 ∧ b.2 = false → PostF k G c.2 x.2}]
  case step =>
    intro s
    refine ⟨fun a y hy => ?_, fun _ _ => ⟨rfl, rfl, rfl, fun _ => Iff.rfl, id⟩⟩
    obtain ⟨n, hsn, ha, hny⟩ := mem_atomic_rel (f := fun s : Tree => (s.slot b.1, s)) hy.2
    simp only at ha hny
    -- Releasing the slot held, then nothing more: the end.
    have finish {y₁ : Tree} (r : Bool) (hpre : PreF k G b.1 s)
        (hy₁ : (y, y₁) ∈ (SetRel.comp RelyF {y | ((), if y.1.lock b.1 = some .me then
          { y.1 with lock := Function.update y.1.lock b.1 none } else y.1) = ((), y.2)}).comp
            RelyF)
        (hr : r = true → k ∈ n.ghost) (hf : r = false → k ∉ G) : PostF k G r y₁ := by
      obtain ⟨m, hym, -, hmy₁⟩ := mem_atomic_rel (f := fun s : Tree => ((),
        if s.lock b.1 = some .me then { s with lock := Function.update s.lock b.1 none } else s))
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
      exact not_mem_of_below hpn.1.1 hpn.2.2.1 (ha.trans hn) hpn.2.2.2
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
      obtain ⟨m, hym, ha₄, hmy₁⟩ := mem_atomic_rel (f := fun s : Tree =>
        if s.lock (b.1 ++ [decide (x < k)]) = none then
          (true, { s with lock := Function.update s.lock (b.1 ++ [decide (x < k)]) (some .me) })
        else (false, s)) hy₁.2
      by_cases hc : m.lock (b.1 ++ [decide (x < k)]) = none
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
        have hbn := below_step hpn.1.1 hpn.2.2.1 ha hval hxk hpn.2.2.2
        have hpm := preF_rely (preF_rely hpn hny) hym
        have hbm : Below m k G (b.1 ++ [decide (x < k)]) :=
          below_rely (preF_rely hpn hny).1 (preF_rely hpn hny).2.2.1 hym
            (below_rely hpn.1 hpn.2.2.1 hny hbn)
        set c := b.1 ++ [decide (x < k)] with hcdef
        have hcp : c ≠ b.1 := fun h => by
          have := congrArg List.length h
          simp [hcdef] at this
        -- Holding both `b.1` and `c`.
        have hi1 : InvF { m with lock := Function.update m.lock c (some .me) } := by
          have := (tryLock_guar c m).2.2.2.2 hpm.1
          simpa [hc] using this
        have hi₁ : InvF y₁ := hmy₁.2.2.2.2 hi1
        have hl₁ : y₁.lock b.1 = some .me :=
          (hmy₁.1 b.1).mp (by simpa [Function.update_of_ne hcp.symm] using hpm.2.1.1)
        have hlc₁ : y₁.lock c = some .me := (hmy₁.1 c).mp (by simp)
        have hother₁ : ∀ q, q ≠ b.1 → q ≠ c → y₁.lock q ≠ some .me := fun q h₁ h₂ e =>
          hpm.2.1.2 q h₁ (by simpa [Function.update_of_ne h₂] using (hmy₁.1 q).mpr e)
        have hG₁ : G ⊆ y₁.ghost := hpm.2.2.1.trans hmy₁.2.2.1
        have hb₁ : Below y₁ k G c := below_rely hi1 hpm.2.2.1 hmy₁ hbm
        -- Releasing `b.1`.
        obtain ⟨m₂, hym₂, -, hm₂y⟩ := mem_atomic_rel (f := fun s : Tree => ((),
          if s.lock b.1 = some .me then { s with lock := Function.update s.lock b.1 none }
          else s)) hy'.2
        have hi₂ := hym₂.2.2.2.2 hi₁
        have hl₂ : m₂.lock b.1 = some .me := (hym₂.1 b.1).mp hl₁
        have hlc₂ : m₂.lock c = some .me := (hym₂.1 c).mp hlc₁
        have hother₂ : ∀ q, q ≠ b.1 → q ≠ c → m₂.lock q ≠ some .me := fun q h₁ h₂ e =>
          hother₁ q h₁ h₂ ((hym₂.1 q).mpr e)
        simp only [hl₂, ite_true] at hm₂y
        have hi₂' : InvF { m₂ with lock := Function.update m₂.lock b.1 none } := by
          have := (unlock_guar b.1 m₂).2.2.2.2 hi₂
          simpa [hl₂] using this
        have hb₂ : Below m₂ k G c := below_rely hi₁ hG₁ hym₂ hb₁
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
    exact hc ⟨hi, hh, hG, below_root s k G⟩

/-- Taking the root's lock: from holding none, it ends holding only the root's. -/
theorem lockRoot_rg (G : Set ℕ) :
    Comp.RGPTriple RelyF GuarF {s | InvF s ∧ HoldsNone s ∧ G ⊆ s.ghost} (lockAt [] : Comp C Unit)
      fun _ => {s | InvF s ∧ HoldsOnly s [] ∧ G ⊆ s.ghost} := by
  unfold lockAt tryLockAt
  rg_vcgen [fun _ _ => rgp RelyF GuarF
    {x | InvF x.1 ∧ HoldsNone x.1 ∧ G ⊆ x.1.ghost → InvF x.2 ∧ HoldsOnly x.2 [] ∧ G ⊆ x.2.ghost}]
  case step =>
    intro s
    have pre {s y : Tree} (h : (s, y) ∈ RelyF) (hs : InvF s ∧ HoldsNone s ∧ G ⊆ s.ghost) :
        InvF y ∧ HoldsNone y ∧ G ⊆ y.ghost :=
      ⟨h.2.2.2.2 hs.1, fun q e => hs.2.1 q ((h.1 q).mpr e), hs.2.2.trans h.2.2.1⟩
    refine ⟨fun a y h => ?_, fun y _ => tryLock_guar [] y⟩
    obtain ⟨n, hsn, ha, hny⟩ := mem_atomic_rel (f := fun s : Tree =>
      if s.lock [] = none then (true, { s with lock := Function.update s.lock [] (some .me) })
      else (false, s)) h.2
    by_cases hn : n.lock [] = none
    · simp only [hn, ite_true] at ha hny
      subst ha
      refine ⟨fun _ hs => ?_, fun h => absurd rfl h⟩
      obtain ⟨hi, hh, hG⟩ := pre hsn hs
      have hi1 : InvF { n with lock := Function.update n.lock [] (some .me) } := by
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

/-- Fine-grained search: from the invariant, holding no lock, with `G` inserted, it answers yes
only if `k` is inserted at the end, and no only if `k` was not in `G`. -/
theorem fine_rg (k : ℕ) (G : Set ℕ) :
    Comp.RGPTriple RelyF GuarF {s | InvF s ∧ HoldsNone s ∧ G ⊆ s.ghost}
      (fine k : Comp C Bool) fun r => {s | PostF k G r s} := by
  unfold fine
  exact (lockRoot_rg G).bind fun _ => handOverHand_rg k G

end Fine

/-! ## The two, side by side

Both implementations refine the same specification of the answer: yes only if the key is
inserted by the end, no only if it was not among the keys inserted at the start. -/

/-- The answer the specification allows, beside inserting writers. -/
def Answer (k : ℕ) (G : Set ℕ) (r : Bool) (s : Tree) : Prop :=
  (r = true → k ∈ s.ghost) ∧ (r = false → k ∉ G)

section SideBySide

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set Tree)] [SyncSteps C Tree]

/-- A weaker postcondition. -/
theorem rgp_post {β : Type} {r g : Set (Tree × Tree)} {p : Set Tree} {m : Comp C β}
    {q q' : β → Set Tree} (h : Comp.RGPTriple r g p m q) (hq : ∀ b s, s ∈ q b → s ∈ q' b) :
    Comp.RGPTriple r g p m q' :=
  Comp.STriple.conseq subset_rfl (fun b => rgp_mono fun x hx => hq b x.2 hx) h

theorem coarse_answer (k : ℕ) (G : Set ℕ) :
    Comp.RGPTriple RelyC GuarC {s | InvC s ∧ s.glock ≠ some .me ∧ G ⊆ s.ghost}
      (coarse k : Comp C Bool) fun r => {s | Answer k G r s} :=
  rgp_post (coarse_rg k G) fun _ _ h => h.2.2

theorem fine_answer (k : ℕ) (G : Set ℕ) :
    Comp.RGPTriple RelyF GuarF {s | InvF s ∧ HoldsNone s ∧ G ⊆ s.ghost}
      (fine k : Comp C Bool) fun r => {s | Answer k G r s} :=
  rgp_post (fine_rg k G) fun _ _ h => h.2.2

end SideBySide

end Showcase.TreeSearch
