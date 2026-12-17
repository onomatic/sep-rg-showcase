import Showcase.S11_TreeSearch

/-!
# 11, continued. The writers, as programs

In S11 the writers are only a rely. Here they are programs: many writers, each with its own name
(`Owner.writer i`), each inserting a key, under either locking discipline. Each keeps to what the
searcher and every other writer rely on, so they run side by side with the searcher by the
parallel rule. The whole system, with the ghost set hidden, is then a specification over the
real state alone.

* **Inserting a key.** A writer walks down as the naive search does, until the key or an empty
  slot (`findSlot`, `walkW`). The way it walked is the way the key lies (`Toward`), so writing the
  key into that empty slot keeps the finished keys a binary search tree (`good_write`).
* **Coarse-grained** (`insertC`): take the whole tree's lock, walk down, write, release.
  **Fine-grained** (`insertF`): take the root's lock, walk hand over hand to the slot where the key
  lies, still holding it, write, release.
* **The ghost set** grows by the key at the step that writes it, and at no other: a writer leaves
  nothing half written. The real writer is a program over the real state. Run on the proofs'
  state, its steps keep the ghost set, except the write, which finishes its key (`onStW`, through
  `RGAlgebra.keep`); so it refines the writer the proofs are about (`map_insertC_le`,
  `map_insertF_le`).
* **Relies and guarantees.** Writer `i` relies on the searcher's discipline for its own name
  (`RelyCo`, `RelyFo`), and that nobody leaves a key half written (`KeepsValid`). It guarantees
  every other thread's rely. Under the fine-grained discipline a writer releases slots it holds,
  which keeps the searcher's invariant only if nothing there is half written. So the fine-grained
  relies and guarantees hold from states with nothing half written (`RelyFW`, `GuarFW`), and the
  searcher's triple is restated likewise (`fine_rg_valid`, by `Comp.RGPTriple.restrict`).
* **The systems** (`coarse_system_rg`, `fine_system_rg`): the searcher beside writers with distinct
  names, nothing else running. The search answers as before, and every writer's key is finished
  at the end. With the ghost set hidden (`coarse_system_tree`, `fine_system_tree`), the real
  searcher beside the real writers is a specification over the real state alone: the search
  answers rightly of the real tree (`TreeAnswer`), and every writer's key is in it (`Inserted`).
-/

namespace Showcase.TreeSearch

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra SepRG SepAlg Optics

/-! ## Writing a key where it belongs -/

/-- Write `k` into slot `p`. -/
def Tree.write (t : Tree) (p : Path) (k : ℕ) : Tree :=
  { t with slot := Function.update t.slot p (some k) }

/-- Write `k` into slot `p` and finish it, if that changes the slot. -/
def finishAt (s : St) (p : Path) (k : ℕ) : St :=
  ⟨s.real.write p k, if s.real.slot p = some k then s.ghost else insert k s.ghost⟩

/-- The way from the root to `p` is the way `k` lies: each slot above holds a finished key other
than `k`, and the way turns towards `k` from it. -/
def Toward (s : St) (k : ℕ) (p : Path) : Prop :=
  ∀ a d r, p = a ++ d :: r → ∃ x, s.real.slot a = some x ∧ x ∈ s.ghost ∧ x ≠ k ∧ d = decide (x < k)

theorem toward_root (s : St) (k : ℕ) : Toward s k [] := fun a d r h => by simp at h

theorem toward_step {s : St} {k x : ℕ} {p : Path} (h : Toward s k p)
    (hp : s.real.slot p = some x) (hx : x ∈ s.ghost) (hne : x ≠ k) :
    Toward s k (p ++ [decide (x < k)]) := by
  intro a d r e
  rcases r.eq_nil_or_concat with rfl | ⟨r', c, rfl⟩
  · obtain ⟨rfl, hd⟩ := List.append_inj' e rfl
    simp only [List.cons.injEq, and_true] at hd
    exact ⟨x, hp, hx, hne, hd.symm⟩
  · have e' : (p ++ [decide (x < k)] : Path) = ((a ++ d :: r' : Path) ++ [c] : Path) := by
      simpa [List.concat_eq_append] using e
    exact h a d r' (List.append_inj' e' rfl).1

/-- The way stays the way while finished keys stay put. -/
theorem toward_stable {s t : St} {k : ℕ} {p : Path} (hgh : s.ghost ⊆ t.ghost)
    (hst : ∀ q, Settled s q → t.real.slot q = s.real.slot q) (h : Toward s k p) :
    Toward t k p := fun a d r e =>
  let ⟨x, hx, hxg, hne, hd⟩ := h a d r e
  ⟨x, (hst a ⟨x, hx, hxg⟩).trans hx, hgh hxg, hne, hd⟩

/-- With nothing half written, a key in a slot is finished. -/
theorem mem_ghost_of_valid {s : St} (hv : AllValid s) {q : Path} {x : ℕ}
    (hq : s.real.slot q = some x) : x ∈ s.ghost := by
  rcases hv q with h | ⟨y, hy, hyg⟩
  · simp [h] at hq
  · rw [hq] at hy
    cases hy
    exact hyg

/-- Below an empty slot every slot is empty. -/
theorem empty_below {s : St} (hg : Good s) (hv : AllValid s) {p : Path}
    (hp : s.real.slot p = none) (r : Path) : s.real.slot (p ++ r) = none := by
  rcases hv (p ++ r) with h | h
  · exact h
  · obtain ⟨x, hx, -⟩ := hg.settled_of_prefix p r h
    simp [hp] at hx

theorem write_slot_self (t : Tree) (p : Path) (k : ℕ) : (t.write p k).slot p = some k := by
  simp [Tree.write]

theorem write_slot_ne (t : Tree) {p q : Path} (k : ℕ) (hq : q ≠ p) :
    (t.write p k).slot q = t.slot q := by
  simp [Tree.write, Function.update_of_ne hq]

theorem finishAt_of_none {s : St} {p : Path} {k : ℕ} (hp : s.real.slot p = none) :
    finishAt s p k = ⟨s.real.write p k, insert k s.ghost⟩ := by
  simp [finishAt, hp]

/-- **Writing a key where it belongs.** At the empty slot at the end of its way, writing `k` and
finishing it keeps the finished keys a binary search tree with nothing half written. -/
theorem good_write {s : St} {p : Path} {k : ℕ} (hg : Good s) (hv : AllValid s)
    (hp : s.real.slot p = none) (ht : Toward s k p) :
    Good (finishAt s p k) ∧ AllValid (finishAt s p k) := by
  rw [finishAt_of_none hp]
  set s' : St := ⟨s.real.write p k, insert k s.ghost⟩
  have hset : ∀ q, Settled s q → q ≠ p := fun q ⟨x, hx, _⟩ e => by simp [e, hp] at hx
  -- What is settled afterwards: `p`, or what was settled before.
  have hset' : ∀ q, Settled s' q → q = p ∨ Settled s q := by
    rintro q ⟨x, hx, -⟩
    by_cases hq : q = p
    · exact Or.inl hq
    · rw [show s'.real.slot q = s.real.slot q from write_slot_ne _ k hq] at hx
      exact Or.inr ⟨x, hx, mem_ghost_of_valid hv hx⟩
  have hkeep : ∀ q, Settled s q → Settled s' q := fun q ⟨x, hx, hxg⟩ =>
    ⟨x, (write_slot_ne _ k (hset q ⟨x, hx, hxg⟩)).trans hx, Set.mem_insert_of_mem k hxg⟩
  refine ⟨⟨fun k' hk' => ?_, fun q d hq => ?_, fun u d r x y hx hxg hy hyg => ?_⟩, fun q => ?_⟩
  · rcases hk' with rfl | hk'
    · exact ⟨p, write_slot_self _ p k'⟩
    · obtain ⟨q, hq⟩ := hg.complete k' hk'
      exact ⟨q, (write_slot_ne _ k (hset q ⟨k', hq, hk'⟩)).trans hq⟩
  · rcases hset' _ hq with e | hq
    · obtain ⟨x, hx, hxg, -, -⟩ := ht q d [] e.symm
      exact hkeep q ⟨x, hx, hxg⟩
    · exact hkeep q (hg.parent q d hq)
  · change (s.real.write p k).slot u = some x at hx
    change (s.real.write p k).slot (u ++ d :: r) = some y at hy
    by_cases hu : u = p
    · subst hu
      rw [write_slot_ne _ k (by simp), empty_below hg hv hp] at hy
      cases hy
    rw [write_slot_ne _ k hu] at hx
    by_cases hd : (u ++ d :: r : Path) = p
    · rw [hd, write_slot_self] at hy
      cases hy
      obtain ⟨x', hx', -, hne, hdk⟩ := ht u d r hd.symm
      rw [hx'] at hx
      cases hx
      subst hdk
      split <;> simp_all
      omega
    · rw [write_slot_ne _ k hd] at hy
      exact hg.order u d r x y hx (mem_ghost_of_valid hv hx) hy (mem_ghost_of_valid hv hy)
  · by_cases hq : q = p
    · subst hq
      exact Or.inr ⟨k, write_slot_self _ q k, Set.mem_insert k _⟩
    · rcases hv q with h | h
      · exact Or.inl ((write_slot_ne _ k hq).trans h)
      · exact Or.inr (hkeep q h)

/-! ## The programs -/

section WriterPrograms

variable {σ : Type} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set σ)] [SyncSteps C σ]
  (v : LawfulLens σ Tree)

/-- Walk down as the naive search does, and say where it stopped and whether it found `k`. -/
noncomputable def findSlot (k : ℕ) : Comp C (Path × Bool) := do
  let mut p : Path := []
  let mut found := false
  repeat
    let x ← readSlot (fun s => (v.get s).slot) p
    if x = none then break
    if x = some k then
      found := true
      break
    p := p ++ [decide (x.getD 0 < k)]
  return (p, found)

/-- Write `k` into slot `p`, in one step: the real writer's write. -/
noncomputable def writeAt (k : ℕ) (p : Path) : Comp C Unit :=
  atomicOn v fun t => ((), t.write p k)

/-- Take the whole tree's lock for writer `i` if it is free, in one step. -/
noncomputable def tryGLockW (i : ℕ) : Comp C Bool :=
  atomicOn v fun t => if t.glock = none then (true, { t with glock := some (.writer i) })
    else (false, t)

/-- Spin until writer `i` holds the whole tree's lock. -/
noncomputable def lockGW (i : ℕ) : Comp C Unit := do
  repeat
    if ← tryGLockW v i then break

/-- Coarse-grained insertion by writer `i`: take the whole tree's lock, walk down to where `k`
lies, write it there unless it is there already (with `wr`), and release the lock. -/
noncomputable def insertC (wr : Path → Comp C Unit) (i k : ℕ) : Comp C Unit := do
  lockGW v i
  let r ← findSlot v k
  if r.2 = false then wr r.1
  unlockG v

/-- Take slot `p`'s lock for writer `i` if it is free, in one step. -/
noncomputable def tryLockAtW (i : ℕ) (p : Path) : Comp C Bool :=
  atomicOn v fun t => if t.lock p = none then
    (true, { t with lock := Function.update t.lock p (some (.writer i)) }) else (false, t)

/-- Spin until writer `i` holds slot `p`'s lock. -/
noncomputable def lockAtW (i : ℕ) (p : Path) : Comp C Unit := do
  repeat
    if ← tryLockAtW v i p then break

/-- Release slot `p`'s lock, if writer `i` holds it. -/
noncomputable def unlockAtW (i : ℕ) (p : Path) : Comp C Unit :=
  atomicOn v fun t => ((), if t.lock p = some (.writer i) then
    { t with lock := Function.update t.lock p none } else t)

/-- Hand over hand from the root, writer `i` holding slot `p`: read it; at the key or an empty
slot, stop, still holding it; otherwise take the lock of the slot the key lies towards, and only
then release `p` and move there. -/
noncomputable def walkW (i k : ℕ) : Comp C (Path × Bool) := do
  let mut p : Path := []
  let mut found := false
  repeat
    let x ← readSlot (fun s => (v.get s).slot) p
    if x = none then break
    if x = some k then
      found := true
      break
    let c := p ++ [decide (x.getD 0 < k)]
    if ← tryLockAtW v i c then
      unlockAtW v i p
      p := c
  return (p, found)

/-- Fine-grained insertion by writer `i`: take the root's lock, walk hand over hand to where `k`
lies, write it there unless it is there already (with `wr`), and release the slot held. -/
noncomputable def insertF (wr : Path → Comp C Unit) (i k : ℕ) : Comp C Unit := do
  lockAtW v i []
  let r ← walkW v i k
  if r.2 = false then wr r.1
  unlockAtW v i r.1

end WriterPrograms

/-- The write in the proofs' state: the real write, finishing the key. -/
noncomputable def finishStep {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set St)]
    [SyncSteps C St] (k : ℕ) (p : Path) : Comp C Unit :=
  Comp.atomic fun s => ((), finishAt s p k)

/-! ## Walking down to where the key lies -/

section Find

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set St)] [SyncSteps C St]

/-- Walking down, with no interference: it stops at the key, finished, or at the empty slot at
the end of the key's way. Nothing changes. -/
theorem findSlot_seq (k : ℕ) (I : Set St) :
    Comp.RGPTriple (Set.diagonal St) (Set.diagonal St) {s | Good s ∧ AllValid s ∧ s ∈ I}
      (findSlot realLens k : Comp C (Path × Bool)) fun r => {s | Good s ∧ AllValid s ∧ s ∈ I ∧
        (r.2 = true → k ∈ s.ghost) ∧ (r.2 = false → s.real.slot r.1 = none ∧ Toward s k r.1)} := by
  unfold findSlot readSlot
  rg_vcgen [fun b c => rgp (Set.diagonal St) (Set.diagonal St)
    {x | Good x.1 ∧ AllValid x.1 ∧ x.1 ∈ I ∧ Toward x.1 k b.1 ∧ b.2 = false →
      Good x.2 ∧ AllValid x.2 ∧ x.2 ∈ I ∧ (c.2 = true → k ∈ x.2.ghost) ∧
        (c.2 = false → x.2.real.slot c.1 = none ∧ Toward x.2 k c.1)}]
  case step =>
    intro s
    refine ⟨fun a y ⟨_, hr⟩ => ?_, fun _ _ => rfl⟩
    obtain ⟨rfl, rfl⟩ := read_diag (slots := fun s : St => (realLens.get s).slot) hr
    refine ⟨?_, fun hn => ⟨?_, ?_⟩⟩
    · rintro hn ⟨hg, hv, hI, ht, hf⟩
      exact ⟨hg, hv, hI, fun h => absurd (hf ▸ h) (by simp), fun _ => ⟨hn, ht⟩⟩
    · rintro hk ⟨hg, hv, hI, -, -⟩
      refine ⟨hg, hv, hI, ?_⟩
      simp [mem_ghost_of_valid hv hk]
    · rintro hk c y ⟨hy, hc⟩ ⟨hg, hv, hI, ht, hf⟩
      obtain rfl := eq_of_rtc_diag hy
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hn
      rw [hx] at hk
      rw [hx, Option.getD_some] at hc
      exact hc ⟨hg, hv, hI, toward_step ht hx (mem_ghost_of_valid hv hx)
        (fun e => hk (by rw [e])), hf⟩
  case vc =>
    rintro s ⟨hg, hv, hI⟩ b y ⟨hy, hc⟩
    obtain rfl := eq_of_rtc_diag hy
    exact hc ⟨hg, hv, hI, toward_root _ k⟩

end Find

/-! ## Facts used by every writer -/

section Facts

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set St)] [SyncSteps C St]

/-- A stronger precondition. -/
theorem rgp_pre {β : Type} {r g : Set (St × St)} {p p' : Set St} {m : Comp C β}
    {q : β → Set St} (h : Comp.RGPTriple r g p m q) (hp : p' ⊆ p) :
    Comp.RGPTriple r g p' m q :=
  Comp.STriple.conseq hp (fun _ => le_rfl) h

/-- Returning at once: what holds holds afterwards. -/
theorem rgp_pure {β : Type} {r g : Set (St × St)} {p : Set St} {q : β → Set St} {b : β}
    (h : p ⊆ q b) : Comp.RGPTriple r g p (Pure.pure b : Comp C β) q := by
  refine Comp.STriple.pure ?_
  calc (τ p : C) = τ p ⋒ τ p := (conj_idem _).symm
    _ ≤ rgSpec r g ⋒ pspec {x | x.2 ∈ q b} :=
        conj_mono ((test_le_nil p).trans (nil_le_rgSpec r g))
          ((test_mono fun s hs => h hs).trans (test_le_pspec _))

end Facts

/-- Two proofs' states with the same slots, locks, lock of the whole tree and ghost set are
equal. -/
theorem st_eq {s t : St} (h₁ : t.real.slot = s.real.slot) (h₂ : t.real.lock = s.real.lock)
    (h₃ : t.real.glock = s.real.glock) (h₄ : t.ghost = s.ghost) : t = s := by
  obtain ⟨⟨_, _, _⟩, _⟩ := s
  obtain ⟨⟨_, _, _⟩, _⟩ := t
  simp_all

theorem allValid_congr {s t : St} (h : AllValid s) (hs : t.real.slot = s.real.slot)
    (hg : t.ghost = s.ghost) : AllValid t := fun q => by
  rcases h q with h | ⟨x, hx, hxg⟩
  · exact Or.inl (by rw [hs]; exact h)
  · exact Or.inr ⟨x, by rw [hs]; exact hx, by rw [hg]; exact hxg⟩

/-- Nobody leaves a key half written. -/
def KeepsValid : Set (St × St) := {x | AllValid x.1 → AllValid x.2}

/-! ## Coarse-grained writers -/

instance (o : Owner) : SetRel.IsRefl (RelyCo o) :=
  ⟨fun _ => ⟨Iff.rfl, fun _ => rfl, subset_rfl, fun _ _ => rfl, id⟩⟩

instance (o : Owner) : SetRel.IsTrans (RelyCo o) :=
  ⟨fun _ _ _ ⟨l₁, e₁, g₁, s₁, i₁⟩ ⟨l₂, e₂, g₂, s₂, i₂⟩ =>
    ⟨l₁.trans l₂, fun h => (e₂ (l₁.mp h)).trans (e₁ h), g₁.trans g₂,
      fun q hq => (s₂ q (settled_of_mono g₁ (s₁ q hq) hq)).trans (s₁ q hq), fun h => i₂ (i₁ h)⟩⟩

/-- What writer `i` relies on under the coarse-grained discipline: the searcher's discipline for
its own name, and nothing half written by anyone. -/
def RelyCW (i : ℕ) : Set (St × St) := RelyCo (.writer i) ∩ KeepsValid

/-- What writer `i` guarantees: every other thread's rely, and nothing half written. -/
def GuarCW (i : ℕ) : Set (St × St) := {x | ∀ o, o ≠ .writer i → x ∈ RelyCo o} ∩ KeepsValid

instance (i : ℕ) : SetRel.IsRefl (RelyCW i) := ⟨fun s => ⟨SetRel.refl _ s, id⟩⟩

instance (i : ℕ) : SetRel.IsTrans (RelyCW i) :=
  ⟨fun _ _ _ ⟨⟨l₁, e₁, g₁, s₁, i₁⟩, v₁⟩ ⟨⟨l₂, e₂, g₂, s₂, i₂⟩, v₂⟩ =>
    ⟨⟨l₁.trans l₂, fun h => (e₂ (l₁.mp h)).trans (e₁ h), g₁.trans g₂,
      fun q hq => (s₂ q (settled_of_mono g₁ (s₁ q hq) hq)).trans (s₁ q hq), fun h => i₂ (i₁ h)⟩,
      fun h => v₂ (v₁ h)⟩⟩

theorem guarCW_refl (i : ℕ) (s : St) : (s, s) ∈ GuarCW i :=
  ⟨fun _ _ => SetRel.refl _ s, id⟩

instance (i : ℕ) : SetRel.IsRefl (GuarCW i) := ⟨guarCW_refl i⟩

/-- A writer keeps to what the searcher relies on. -/
theorem guarCW_sub_relyC (i : ℕ) : GuarCW i ⊆ RelyC := fun _ hx => hx.1 .me (by simp)

/-- And to what every other writer relies on. -/
theorem guarCW_sub_relyCW {i j : ℕ} (hij : i ≠ j) : GuarCW i ⊆ RelyCW j :=
  fun _ hx => ⟨hx.1 _ (by simpa using hij.symm), hx.2⟩

/-- The searcher keeps to what every writer relies on. -/
theorem guarC_sub_relyCW (i : ℕ) : GuarC ⊆ RelyCW i := by
  rintro ⟨s, t⟩ ⟨hsl, hlk, hgh, hgl, hinv⟩
  refine ⟨⟨hgl i, fun h => st_eq hsl hlk ((hgl i).mp h |>.trans h.symm) hgh,
    hgh.symm.le, fun q _ => by rw [hsl], hinv⟩, fun hv => allValid_congr hv hsl hgh⟩

/-- Writer `i` may start: the finished keys a search tree, nothing half written, and it does not
hold the lock. -/
def WPreC (i : ℕ) : Set St :=
  {s | Good s ∧ AllValid s ∧ s.real.glock ≠ some (.writer i)}

/-- Writer `i` holds the whole tree's lock. -/
def HeldW (i : ℕ) : Set St := {s | s.real.glock = some (.writer i)}

theorem wpreC_rely {i : ℕ} {s y : St} (h : (s, y) ∈ RelyCW i) (hs : s ∈ WPreC i) :
    y ∈ WPreC i :=
  ⟨(h.1.2.2.2.2 ⟨hs.1, fun _ => hs.2.1⟩).1, h.2 hs.2.1, fun e => hs.2.2 (h.1.1.mpr e)⟩

/-- A step changing only the lock of the whole tree, between free and writer `i`, keeps to
writer `i`'s guarantee. -/
theorem glock_guarCW {i : ℕ} {s t : St} (hsl : t.real.slot = s.real.slot) (hgh : t.ghost = s.ghost)
    (hs : s.real.glock = none ∨ s.real.glock = some (.writer i))
    (ht : t.real.glock = none ∨ t.real.glock = some (.writer i))
    (hv : (∀ j, t.real.glock ≠ some (.writer j)) → AllValid s) :
    (s, t) ∈ GuarCW i := by
  have hgood : Good s → Good t := fun h => h.congr hsl hgh
  refine ⟨fun o ho => ⟨?_, fun h => ?_, hgh.symm.le, fun q _ => by rw [hsl], fun hi =>
    ⟨hgood hi.1, fun hn => allValid_congr (hv hn) hsl hgh⟩⟩, fun h => allValid_congr h hsl hgh⟩
  · constructor <;> intro h <;> rcases hs with hs | hs <;> rcases ht with ht | ht <;>
      simp_all
  · rcases hs with hs | hs <;> rw [hs] at h <;> simp_all

section Coarse

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set St)] [SyncSteps C St]

theorem lockGW_rg (i : ℕ) :
    Comp.RGPTriple (RelyCW i) (GuarCW i) (WPreC i) (lockGW realLens i : Comp C Unit)
      fun _ => {s | s ∈ HeldW i ∧ Good s ∧ AllValid s} := by
  unfold lockGW tryGLockW atomicOn
  rg_vcgen [fun _ _ => rgp (RelyCW i) (GuarCW i)
    {x | x.1 ∈ WPreC i → x.2 ∈ HeldW i ∧ Good x.2 ∧ AllValid x.2}]
  case step =>
    intro s
    refine ⟨fun a y h => ?_, fun y hy => ?_⟩
    · obtain ⟨n, hsn, ha, hny⟩ := mem_atomicOn_rel (f := fun t : Tree =>
        if t.glock = none then (true, { t with glock := some (.writer i) }) else (false, t)) h.2
      by_cases hn : n.real.glock = none
      · simp only [hn, ite_true] at ha hny
        subst ha
        refine ⟨fun _ hs => ?_, fun h => absurd rfl h⟩
        obtain ⟨hg, hv, -⟩ := wpreC_rely hsn hs
        have hy : y = { n with real := { n.real with glock := some (.writer i) } } :=
          hny.1.2.1 rfl
        rw [hy]
        exact ⟨rfl, hg.congr rfl rfl, allValid_congr hv rfl rfl⟩
      · simp only [hn, ite_false] at ha hny
        subst ha
        refine ⟨fun h => absurd h (by simp), fun _ y₁ ⟨_, hc⟩ hs => hc ?_⟩
        exact wpreC_rely hny (wpreC_rely hsn hs)
    · change (y, { y with real := (if y.real.glock = none then
        (true, { y.real with glock := some (.writer i) }) else (false, y.real)).2 }) ∈ GuarCW i
      by_cases hn : y.real.glock = none
      · simp only [hn, ite_true]
        exact glock_guarCW rfl rfl (Or.inl hn) (Or.inr rfl) fun h => absurd rfl (h i)
      · simp only [hn, ite_false]
        exact guarCW_refl i y
  case vc =>
    intro s hs y ⟨_, hc⟩
    exact hc hs

/-- Holding the lock, nothing else happens: the walk down is proved with no interference and
holds under the discipline (`Comp.RGPTriple.restrict`). -/
theorem findSlot_held (i k : ℕ) :
    Comp.RGPTriple (RelyCW i) (GuarCW i) {s | Good s ∧ AllValid s ∧ s ∈ HeldW i}
      (findSlot realLens k : Comp C (Path × Bool)) fun r => {s | Good s ∧ AllValid s ∧
        s ∈ HeldW i ∧ (r.2 = true → k ∈ s.ghost) ∧
        (r.2 = false → s.real.slot r.1 = none ∧ Toward s k r.1)} :=
  (findSlot_seq k (HeldW i)).restrict (S := HeldW i) (r := RelyCW i) (g := GuarCW i)
    (fun _ hs => hs.2.2)
    (fun x hx h => by rcases hx with hx | hx <;> exact (show x.1 = x.2 from hx) ▸ h)
    (fun x hx (h : x.1.real.glock = some (.writer i)) => (hx.1.2.1 h).symm)
    (fun x hx _ => by
      obtain ⟨a, b⟩ := x
      change a = b at hx
      subst hx
      exact guarCW_refl i a)

/-- Holding the lock, writing the key where it belongs and finishing it keeps to the
guarantee. -/
theorem write_rg (i k : ℕ) (p : Path) :
    Comp.RGPTriple (RelyCW i) (GuarCW i)
      {s | Good s ∧ AllValid s ∧ s ∈ HeldW i ∧ s.real.slot p = none ∧ Toward s k p}
      (finishStep k p : Comp C Unit) fun _ => {s | Good s ∧ AllValid s ∧ s ∈ HeldW i ∧
        k ∈ s.ghost} := by
  unfold finishStep
  rg_vcgen
  rintro s ⟨hg, hv, hh, hp, ht⟩
  have hgw := good_write hg hv hp ht
  have hfin : finishAt s p k = ⟨s.real.write p k, insert k s.ghost⟩ := finishAt_of_none hp
  refine ⟨fun a y h => ?_, fun y hy => ?_⟩
  · obtain ⟨n, hsn, -, hny⟩ := mem_atomic_rel (f := fun s : St => ((), finishAt s p k)) h.2
    have e : n = s := hsn.1.2.1 hh
    subst e
    simp only at hny
    have hh' : finishAt n p k ∈ HeldW i := by rw [hfin]; exact hh
    have e : y = finishAt n p k := hny.1.2.1 hh'
    subst e
    rw [hfin] at hgw ⊢
    exact ⟨hgw.1, hgw.2, hh, Set.mem_insert k _⟩
  · obtain rfl : y = s := hy.1.2.1 hh
    rw [hfin] at hgw ⊢
    have hset : ∀ q, Settled y q → q ≠ p := fun q ⟨x, hx, _⟩ e => by simp [e, hp] at hx
    refine ⟨fun o ho => ⟨Iff.rfl, fun h => ?_, Set.subset_insert k _,
      fun q hq => write_slot_ne _ k (hset q hq), fun _ => ⟨hgw.1, fun _ => hgw.2⟩⟩,
      fun _ => hgw.2⟩
    exact absurd (hh.symm.trans h) (by simpa using ho.symm)

/-- Release the lock, the key finished. -/
theorem unlockW_rg (i k : ℕ) :
    Comp.RGPTriple (RelyCW i) (GuarCW i)
      {s | Good s ∧ AllValid s ∧ s ∈ HeldW i ∧ k ∈ s.ghost}
      (unlockG realLens : Comp C Unit) fun _ => {s | s ∈ WPreC i ∧ k ∈ s.ghost} := by
  unfold unlockG atomicOn
  rg_vcgen
  rintro s ⟨hg, hv, hh, hk⟩
  refine ⟨fun a y h => ?_, fun y hy => ?_⟩
  · obtain ⟨n, hsn, -, hny⟩ := mem_atomicOn_rel
      (f := fun t : Tree => ((), { t with glock := none })) h.2
    have e : n = s := hsn.1.2.1 hh
    subst e
    have hpre : { n with real := { n.real with glock := none } } ∈ WPreC i :=
      ⟨hg.congr rfl rfl, allValid_congr hv rfl rfl, by simp⟩
    exact ⟨wpreC_rely hny hpre, hny.1.2.2.1 hk⟩
  · obtain rfl : y = s := hy.1.2.1 hh
    exact glock_guarCW rfl rfl (Or.inr hh) (Or.inl rfl) fun _ => hv

/-- **A coarse-grained writer.** Writer `i` inserts `k`, keeping to what the searcher and the other
writers rely on; when it is done, `k` is finished. -/
theorem insertC_rg (i k : ℕ) :
    Comp.RGPTriple (RelyCW i) (GuarCW i) (WPreC i)
      (insertC realLens (finishStep k) i k : Comp C Unit)
      fun _ => {s | s ∈ WPreC i ∧ k ∈ s.ghost} := by
  unfold insertC
  refine Comp.RGPTriple.bind (lockGW_rg i) fun _ => ?_
  refine Comp.RGPTriple.bind (rgp_pre (findSlot_held i k) fun s hs => ⟨hs.2.1, hs.2.2, hs.1⟩)
    fun r => ?_
  cases hr : r.2
  · simp only [ite_true]
    exact Comp.RGPTriple.bind (rgp_pre (write_rg i k r.1)
      fun s hs => ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2 trivial⟩) fun _ => unlockW_rg i k
  · simp only [Bool.true_eq_false, ite_false]
    exact rgp_pre (unlockW_rg i k) fun s hs => ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1 trivial⟩

end Coarse

/-! ## Writers side by side -/

section Together

variable {C : Type*} [RelyGuaranteeAlgebra C]

/-- Writers side by side: each `(i, k)` inserts `k` as writer `i`, by `ins`. -/
noncomputable def together (ins : ℕ → ℕ → Comp C Unit) : List (ℕ × ℕ) → Comp C Unit
  | [] => pure ()
  | (i, k) :: ws => do
    let _ ← Comp.par (ins i k) (together ins ws)
    pure ()

theorem together_mono {ins ins' : ℕ → ℕ → Comp C Unit} (h : ∀ i k, ins i k ≤ ins' i k)
    (ws : List (ℕ × ℕ)) : together ins ws ≤ together ins' ws := by
  induction ws with
  | nil => exact le_rfl
  | cons w ws ih =>
    obtain ⟨i, k⟩ := w
    exact Comp.bind_mono (Comp.par_mono (h i k) ih) fun _ => le_rfl

end Together

/-- What the writers `ws` rely on: what each of them does. -/
def RelyCWs (ws : List (ℕ × ℕ)) : Set (St × St) := {x | ∀ w ∈ ws, x ∈ RelyCW w.1}

/-- What the writers `ws` guarantee: every thread's rely but theirs, and nothing half written. -/
def GuarCWs (ws : List (ℕ × ℕ)) : Set (St × St) :=
  {x | ∀ o, (∀ w ∈ ws, o ≠ .writer w.1) → x ∈ RelyCo o} ∩ KeepsValid

/-- The writers `ws` may start. -/
def WPreCs (ws : List (ℕ × ℕ)) : Set St :=
  {s | Good s ∧ AllValid s ∧ ∀ w ∈ ws, s.real.glock ≠ some (.writer w.1)}

theorem guarC_sub_relyCWs (ws : List (ℕ × ℕ)) : GuarC ⊆ RelyCWs ws :=
  fun _ hx w _ => guarC_sub_relyCW w.1 hx

theorem guarCWs_sub_relyC (ws : List (ℕ × ℕ)) : GuarCWs ws ⊆ RelyC :=
  fun _ hx => hx.1 .me fun _ _ => by simp

section Coarse

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set St)] [SyncSteps C St]

/-- **Coarse-grained writers side by side**, with distinct names: they keep to one another's
relies, and when they are done every key is finished. -/
theorem together_rg (ws : List (ℕ × ℕ)) (hnd : (ws.map Prod.fst).Nodup) :
    Comp.RGPTriple (RelyCWs ws) (GuarCWs ws) (WPreCs ws)
      (together (fun i k => insertC realLens (finishStep k) i k : ℕ → ℕ → Comp C Unit) ws)
      fun _ => {s | s ∈ WPreCs ws ∧ ∀ w ∈ ws, w.2 ∈ s.ghost} := by
  induction ws with
  | nil => exact rgp_pure fun s hs => ⟨hs, by simp⟩
  | cons w ws ih =>
    obtain ⟨i, k⟩ := w
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    obtain ⟨hi, hnd⟩ := hnd
    have hne : ∀ w ∈ ws, i ≠ w.1 := fun w hw e => hi ⟨w, hw, e.symm⟩
    refine Comp.RGPTriple.bind (rgp_pre (Comp.RGPTriple.par (insertC_rg i k) (ih hnd) ?_ ?_ ?_)
      fun s hs => ⟨⟨hs.1, hs.2.1, hs.2.2 _ List.mem_cons_self⟩,
        ⟨hs.1, hs.2.1, fun w hw => hs.2.2 w (List.mem_cons_of_mem _ hw)⟩⟩) fun _ => ?_
    · rintro x (hx | hx)
      · exact hx _ List.mem_cons_self
      · exact ⟨hx.1 _ fun w hw => by simpa using hne w hw, hx.2⟩
    · rintro x (hx | hx) w hw
      · exact hx w (List.mem_cons_of_mem _ hw)
      · exact guarCW_sub_relyCW (hne w hw) hx
    · rintro x (hx | hx)
      · exact ⟨fun o ho => hx.1 o (ho _ List.mem_cons_self), hx.2⟩
      · exact ⟨fun o ho => hx.1 o fun w hw => ho w (List.mem_cons_of_mem _ hw), hx.2⟩
    · refine rgp_pure fun s ⟨⟨hs, hk⟩, hs', hks⟩ => ⟨⟨hs.1, hs.2.1, ?_⟩, ?_⟩
      · rintro w (_ | ⟨_, hw⟩)
        · exact hs.2.2
        · exact hs'.2.2 w hw
      · rintro w (_ | ⟨_, hw⟩)
        · exact hk
        · exact hks w hw

/-- **The coarse-grained system**: the searcher beside writers with distinct names, nothing else
running. The searcher answers as before, and every writer's key is finished at the end. -/
theorem coarse_system_rg (k : ℕ) (G : Set ℕ) (ws : List (ℕ × ℕ))
    (hnd : (ws.map Prod.fst).Nodup) :
    Comp.RGPTriple ∅ Set.univ
      ({s | InvC s ∧ s.real.glock ≠ some .me ∧ G ⊆ s.ghost} ∩ WPreCs ws)
      (Comp.par (coarse realLens k)
        (together (fun i k => insertC realLens (finishStep k) i k) ws) : Comp C (Bool × Unit))
      fun b => {s | InvC s ∧ s.real.glock ≠ some .me ∧ (b.1 = true → k ∈ s.ghost) ∧
        (b.1 = false → k ∉ G)} ∩ {s | s ∈ WPreCs ws ∧ ∀ w ∈ ws, w.2 ∈ s.ghost} :=
  Comp.RGPTriple.par (coarse_rg k G) (together_rg ws hnd)
    (Set.union_subset (Set.empty_subset _) (guarCWs_sub_relyC ws))
    (Set.union_subset (Set.empty_subset _) (guarC_sub_relyCWs ws)) (Set.subset_univ _)

end Coarse


/-! ## Fine-grained writers

Under the fine-grained discipline a writer releases slots it holds, and that keeps the searcher's
invariant only if what it leaves there is finished. Every thread keeps nothing half written, so
the writers' relies and guarantees are stated from such states (`RelyFW`, `GuarFW`); the
searcher's triple is restated likewise for the system. -/

instance (o : Owner) : SetRel.IsRefl (RelyFo o) :=
  ⟨fun _ => ⟨fun _ => Iff.rfl, fun _ _ => rfl, subset_rfl, fun _ _ => rfl, id⟩⟩

theorem relyFo_trans {o : Owner} {s m t : St} (h₁ : (s, m) ∈ RelyFo o)
    (h₂ : (m, t) ∈ RelyFo o) : (s, t) ∈ RelyFo o :=
  let ⟨l₁, h₁', g₁, s₁, i₁⟩ := h₁
  let ⟨l₂, h₂', g₂, s₂, i₂⟩ := h₂
  ⟨fun q => (l₁ q).trans (l₂ q), fun q h => (h₂' q ((l₁ q).mp h)).trans (h₁' q h),
    g₁.trans g₂, fun q hq => (s₂ q (settled_of_mono g₁ (s₁ q hq) hq)).trans (s₁ q hq),
    fun h => i₂ (i₁ h)⟩

/-- What writer `i` relies on under the fine-grained discipline, from states with nothing half
written: the searcher's discipline for its own name; and nothing is left half written. -/
def RelyFW (i : ℕ) : Set (St × St) :=
  {x | AllValid x.1 → x ∈ RelyFo (.writer i)} ∩ KeepsValid

/-- What writer `i` guarantees: from states with nothing half written, every other thread's
rely; and it leaves nothing half written. -/
def GuarFW (i : ℕ) : Set (St × St) :=
  {x | AllValid x.1 → ∀ o, o ≠ .writer i → x ∈ RelyFo o} ∩ KeepsValid

/-- The searcher's fine-grained rely, from states with nothing half written. -/
def RelyFv : Set (St × St) := {x | AllValid x.1 → x ∈ RelyF} ∩ KeepsValid

instance (i : ℕ) : SetRel.IsRefl (RelyFW i) := ⟨fun s => ⟨fun _ => SetRel.refl _ s, id⟩⟩

instance (i : ℕ) : SetRel.IsTrans (RelyFW i) :=
  ⟨fun _ _ _ ⟨h₁, v₁⟩ ⟨h₂, v₂⟩ => ⟨fun hv => relyFo_trans (h₁ hv) (h₂ (v₁ hv)),
    fun h => v₂ (v₁ h)⟩⟩

theorem guarFW_refl (i : ℕ) (s : St) : (s, s) ∈ GuarFW i :=
  ⟨fun _ _ _ => SetRel.refl _ s, id⟩

instance (i : ℕ) : SetRel.IsRefl (GuarFW i) := ⟨guarFW_refl i⟩

theorem guarFW_sub_relyFv (i : ℕ) : GuarFW i ⊆ RelyFv :=
  fun _ hx => ⟨fun hv => hx.1 hv .me (by simp), hx.2⟩

theorem guarFW_sub_relyFW {i j : ℕ} (hij : i ≠ j) : GuarFW i ⊆ RelyFW j :=
  fun _ hx => ⟨fun hv => hx.1 hv _ (by simpa using hij.symm), hx.2⟩

theorem guarF_sub_relyFW (i : ℕ) : GuarF ⊆ RelyFW i := by
  rintro ⟨s, t⟩ ⟨hsl, hgh, -, hlk, hinv⟩
  exact ⟨fun _ => ⟨fun q => hlk q i, fun q _ => by rw [hsl], hgh.symm.le, fun q _ => by rw [hsl],
    hinv⟩, fun hv => allValid_congr hv hsl hgh⟩

theorem invF_of_valid {s : St} (hg : Good s) (hv : AllValid s) : InvF s := ⟨hg, fun q _ => hv q⟩

/-- Writer `i` holds exactly slot `p`'s lock. -/
def HoldsOnlyW (i : ℕ) (s : St) (p : Path) : Prop :=
  s.real.lock p = some (.writer i) ∧ ∀ q, q ≠ p → s.real.lock q ≠ some (.writer i)

/-- Writer `i` holds no lock. -/
def HoldsNoneW (i : ℕ) (s : St) : Prop := ∀ q, s.real.lock q ≠ some (.writer i)

/-- A step changing only the locks writer `i` takes or releases keeps to its guarantee. -/
theorem locks_guarFW {i : ℕ} {s t : St} (hsl : t.real.slot = s.real.slot)
    (hgh : t.ghost = s.ghost)
    (hlk : ∀ q, t.real.lock q ≠ s.real.lock q →
      (s.real.lock q = none ∨ s.real.lock q = some (.writer i)) ∧
      (t.real.lock q = none ∨ t.real.lock q = some (.writer i))) :
    (s, t) ∈ GuarFW i := by
  refine ⟨fun hv o ho => ⟨fun q => ?_, fun q _ => by rw [hsl], hgh.symm.le,
    fun q _ => by rw [hsl], fun hi => ⟨hi.1.congr hsl hgh, fun q _ => ?_⟩⟩,
    fun hv => allValid_congr hv hsl hgh⟩
  · by_cases hq : t.real.lock q = s.real.lock q
    · rw [hq]
    · obtain ⟨hs, ht⟩ := hlk q hq
      constructor <;> intro h <;> rcases hs with hs | hs <;> rcases ht with ht | ht <;>
        simp_all
  · exact allValid_congr hv hsl hgh q

/-- Taking a free lock keeps to writer `i`'s guarantee. -/
theorem tryLockW_guar (i : ℕ) (c : Path) (s : St) :
    (s, { s with real := (if s.real.lock c = none then
      (true, { s.real with lock := Function.update s.real.lock c (some (.writer i)) })
      else (false, s.real)).2 }) ∈ GuarFW i := by
  by_cases h : s.real.lock c = none
  · simp only [h, ite_true]
    refine locks_guarFW rfl rfl fun q hq => ?_
    by_cases hqc : q = c
    · subst hqc
      simp [h]
    · simp [Function.update_of_ne hqc] at hq
  · simp only [h, ite_false]
    exact guarFW_refl i s

/-- Releasing a lock writer `i` holds keeps to its guarantee. -/
theorem unlockW_guar (i : ℕ) (p : Path) (s : St) :
    (s, { s with real := if s.real.lock p = some (.writer i) then
      { s.real with lock := Function.update s.real.lock p none } else s.real }) ∈ GuarFW i := by
  by_cases h : s.real.lock p = some (.writer i)
  · simp only [h, ite_true]
    refine locks_guarFW rfl rfl fun q hq => ?_
    by_cases hqp : q = p
    · subst hqp
      simp [h]
    · simp [Function.update_of_ne hqp] at hq
  · simp only [h, ite_false]
    exact guarFW_refl i s

/-- Writer `i` may start under the fine-grained discipline. -/
def WPreF (i : ℕ) : Set St := {s | Good s ∧ AllValid s ∧ HoldsNoneW i s}

theorem good_rely {i : ℕ} {s y : St} (h : (s, y) ∈ RelyFW i) (hg : Good s) (hv : AllValid s) :
    Good y ∧ AllValid y :=
  ⟨((h.1 hv).2.2.2.2 (invF_of_valid hg hv)).1, h.2 hv⟩

theorem wpreF_rely {i : ℕ} {s y : St} (h : (s, y) ∈ RelyFW i) (hs : s ∈ WPreF i) :
    y ∈ WPreF i :=
  ⟨(good_rely h hs.1 hs.2.1).1, (good_rely h hs.1 hs.2.1).2,
    fun q e => hs.2.2 q (((h.1 hs.2.1).1 q).mpr e)⟩

/-- The walk's invariant at slot `p`. -/
def PreW (i k : ℕ) (p : Path) (s : St) : Prop :=
  Good s ∧ AllValid s ∧ HoldsOnlyW i s p ∧ Toward s k p

theorem preW_rely {i k : ℕ} {p : Path} {s y : St} (h : PreW i k p s) (hr : (s, y) ∈ RelyFW i) :
    PreW i k p y :=
  have hr' := hr.1 h.2.1
  ⟨(good_rely hr h.1 h.2.1).1, (good_rely hr h.1 h.2.1).2,
    ⟨(hr'.1 p).mp h.2.2.1.1, fun q hq e => h.2.2.1.2 q hq ((hr'.1 q).mpr e)⟩,
    toward_stable hr'.2.2.1 hr'.2.2.2.1 h.2.2.2⟩

/-- Where the walk ends: still holding the slot, at the key, finished, or at the empty slot at
the end of its way. -/
def PostW (i k : ℕ) (r : Path × Bool) (s : St) : Prop :=
  Good s ∧ AllValid s ∧ HoldsOnlyW i s r.1 ∧ (r.2 = true → k ∈ s.ghost) ∧
    (r.2 = false → s.real.slot r.1 = none ∧ Toward s k r.1)

theorem postW_rely {i k : ℕ} {r : Path × Bool} {s y : St} (h : PostW i k r s)
    (hr : (s, y) ∈ RelyFW i) : PostW i k r y :=
  have hr' := hr.1 h.2.1
  ⟨(good_rely hr h.1 h.2.1).1, (good_rely hr h.1 h.2.1).2,
    ⟨(hr'.1 r.1).mp h.2.2.1.1, fun q hq e => h.2.2.1.2 q hq ((hr'.1 q).mpr e)⟩,
    fun hb => hr'.2.2.1 (h.2.2.2.1 hb), fun hb => ⟨(hr'.2.1 r.1 h.2.2.1.1).trans (h.2.2.2.2 hb).1,
      toward_stable hr'.2.2.1 hr'.2.2.2.1 (h.2.2.2.2 hb).2⟩⟩

section Fine

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set St)] [SyncSteps C St]

theorem walkW_rg (i k : ℕ) :
    Comp.RGPTriple (RelyFW i) (GuarFW i) {s | PreW i k [] s}
      (walkW realLens i k : Comp C (Path × Bool)) fun r => {s | PostW i k r s} := by
  unfold walkW readSlot tryLockAtW unlockAtW atomicOn
  rg_vcgen [fun b c => rgp (RelyFW i) (GuarFW i) {x | PreW i k b.1 x.1 ∧ b.2 = false →
    PostW i k c x.2}]
  case step =>
    intro s
    refine ⟨fun a y hy => ?_, fun _ _ => guarFW_refl i _⟩
    obtain ⟨n, hsn, ha, hny⟩ := mem_atomic_rel (f := fun s : St => (s.real.slot b.1, s)) hy.2
    simp only at ha hny
    refine ⟨?_, fun hn => ⟨?_, fun hk => ⟨fun a₄ y₁ hy₁ => ?_, fun y₁ _ => tryLockW_guar i _ y₁⟩⟩⟩
    · -- An empty slot: stop there, holding it.
      rintro hn ⟨hpre, hb⟩
      have hpn := preW_rely hpre hsn
      have hpy := preW_rely hpn hny
      refine ⟨hpy.1, hpy.2.1, hpy.2.2.1, fun h => absurd (hb ▸ h) (by simp),
        fun _ => ⟨?_, hpy.2.2.2⟩⟩
      rw [((hny.1 hpn.2.1).2.1 b.1 hpn.2.2.1.1), ha, hn]
    · -- The key: finished.
      rintro hk ⟨hpre, hb⟩
      have hpn := preW_rely hpre hsn
      have hpy := preW_rely hpn hny
      refine ⟨hpy.1, hpy.2.1, hpy.2.2.1, fun _ => ?_, fun h => absurd h (by simp)⟩
      rw [hk] at ha
      exact (hny.1 hpn.2.1).2.2.1 (mem_ghost_of_valid hpn.2.1 ha)
    · -- Another key: take the next slot's lock, if free, and move there; else retry.
      obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.mp hn
      simp only [Option.getD_some]
      have hxk : x ≠ k := fun e => hk (by rw [e])
      set c := b.1 ++ [decide (x < k)] with hcdef
      have hcp : c ≠ b.1 := fun h => by
        have := congrArg List.length h
        simp [hcdef] at this
      obtain ⟨m, hym, ha₄, hmy₁⟩ := mem_atomicOn_rel (f := fun t : Tree =>
        if t.lock c = none then
          (true, { t with lock := Function.update t.lock c (some (.writer i)) })
        else (false, t)) hy₁.2
      by_cases hcm : m.real.lock c = none
      · simp only [hcm, ite_true] at ha₄ hmy₁
        subst ha₄
        refine ⟨fun _ => ⟨fun _ y' hy' c' y₂ ⟨_, hc'⟩ ⟨hpre, hb⟩ => hc' ⟨?_, hb⟩,
          fun _ _ => unlockW_guar i _ _⟩, fun h => absurd rfl h⟩
        have hpn := preW_rely hpre hsn
        have hpy := preW_rely hpn hny
        have hpm := preW_rely hpy hym
        have hxn : x ∈ n.ghost := mem_ghost_of_valid hpn.2.1 ha
        have htm : Toward m k c := toward_stable ((hym.1 hpy.2.1).2.2.1)
          ((hym.1 hpy.2.1).2.2.2.1) (toward_stable ((hny.1 hpn.2.1).2.2.1)
            ((hny.1 hpn.2.1).2.2.2.1) (toward_step hpn.2.2.2 ha hxn hxk))
        -- Holding both `b.1` and `c`.
        set m' : St := { m with real := { m.real with
          lock := (Function.update m.real.lock c (some (.writer i))) } }
        have hvm' : AllValid m' := allValid_congr hpm.2.1 rfl rfl
        have hgm' : Good m' := hpm.1.congr rfl rfl
        have hr₁ := hmy₁.1 hvm'
        have hv₁ : AllValid y₁ := hmy₁.2 hvm'
        have hg₁ : Good y₁ := (hr₁.2.2.2.2 (invF_of_valid hgm' hvm')).1
        have hl₁ : y₁.real.lock b.1 = some (.writer i) :=
          (hr₁.1 b.1).mp (by simpa [m', Function.update_of_ne hcp.symm] using hpm.2.2.1.1)
        have hlc₁ : y₁.real.lock c = some (.writer i) := (hr₁.1 c).mp (by simp [m'])
        have hother₁ : ∀ q, q ≠ b.1 → q ≠ c → y₁.real.lock q ≠ some (.writer i) := by
          intro q h₁ h₂ e
          have e' := (hr₁.1 q).mpr e
          simp only [m', Function.update_of_ne h₂] at e'
          exact hpm.2.2.1.2 q h₁ e'
        have ht₁ : Toward y₁ k c := toward_stable hr₁.2.2.1 hr₁.2.2.2.1 htm
        -- Releasing `b.1`.
        obtain ⟨m₂, hym₂, -, hm₂y⟩ := mem_atomicOn_rel (f := fun t : Tree => ((),
          if t.lock b.1 = some (.writer i) then { t with lock := Function.update t.lock b.1 none }
          else t)) hy'.2
        have hr₂ := hym₂.1 hv₁
        have hv₂ : AllValid m₂ := hym₂.2 hv₁
        have hg₂ : Good m₂ := (hr₂.2.2.2.2 (invF_of_valid hg₁ hv₁)).1
        have hl₂ : m₂.real.lock b.1 = some (.writer i) := (hr₂.1 b.1).mp hl₁
        have hlc₂ : m₂.real.lock c = some (.writer i) := (hr₂.1 c).mp hlc₁
        have hother₂ : ∀ q, q ≠ b.1 → q ≠ c → m₂.real.lock q ≠ some (.writer i) :=
          fun q h₁ h₂ e => hother₁ q h₁ h₂ ((hr₂.1 q).mpr e)
        have ht₂ : Toward m₂ k c := toward_stable hr₂.2.2.1 hr₂.2.2.2.1 ht₁
        simp only [hl₂, ite_true] at hm₂y
        refine preW_rely (s := { m₂ with real := { m₂.real with
          lock := (Function.update m₂.real.lock b.1 none) } }) ⟨hg₂.congr rfl rfl,
          allValid_congr hv₂ rfl rfl,
          ⟨by simpa [Function.update_of_ne hcp] using hlc₂, fun q hq => ?_⟩, ht₂⟩ hm₂y
        by_cases h₁ : q = b.1
        · subst h₁
          simp
        · simpa [Function.update_of_ne h₁] using hother₂ q h₁ hq
      · simp only [hcm, ite_false] at ha₄ hmy₁
        subst ha₄
        refine ⟨fun h => absurd h (by simp), fun _ c' y₂ ⟨_, hc'⟩ ⟨hpre, hb⟩ => hc' ⟨?_, hb⟩⟩
        exact preW_rely (preW_rely (preW_rely (preW_rely hpre hsn) hny) hym) hmy₁
  case vc =>
    rintro s hs b y ⟨_, hc⟩
    exact hc hs

end Fine

/-- At the empty slot at the end of the key's way, holding it: stable under the rely, since the
slot held does not change. -/
def AtEmpty (i k : ℕ) (p : Path) (s : St) : Prop := PreW i k p s ∧ s.real.slot p = none

theorem atEmpty_rely {i k : ℕ} {p : Path} {s y : St} (h : AtEmpty i k p s)
    (hr : (s, y) ∈ RelyFW i) : AtEmpty i k p y :=
  ⟨preW_rely h.1 hr, ((hr.1 h.1.2.1).2.1 p h.1.2.2.1.1).trans h.2⟩

/-- Done, holding slot `p`, the key finished. -/
def DoneAt (i k : ℕ) (p : Path) (s : St) : Prop :=
  Good s ∧ AllValid s ∧ HoldsOnlyW i s p ∧ k ∈ s.ghost

theorem doneAt_rely {i k : ℕ} {p : Path} {s y : St} (h : DoneAt i k p s)
    (hr : (s, y) ∈ RelyFW i) : DoneAt i k p y :=
  have hr' := hr.1 h.2.1
  ⟨(good_rely hr h.1 h.2.1).1, (good_rely hr h.1 h.2.1).2,
    ⟨(hr'.1 p).mp h.2.2.1.1, fun q hq e => h.2.2.1.2 q hq ((hr'.1 q).mpr e)⟩, hr'.2.2.1 h.2.2.2⟩

/-- Writing the key where it belongs, holding its slot, keeps to writer `i`'s guarantee. -/
theorem write_guarFW {i k : ℕ} {p : Path} {s : St} (h : AtEmpty i k p s) :
    (s, finishAt s p k) ∈ GuarFW i := by
  obtain ⟨⟨hg, hv, hh, ht⟩, hp⟩ := h
  have hgw := good_write hg hv hp ht
  rw [finishAt_of_none hp] at hgw ⊢
  have hset : ∀ q, Settled s q → q ≠ p := fun q ⟨x, hx, _⟩ e => by simp [e, hp] at hx
  refine ⟨fun _ o ho => ⟨fun _ => Iff.rfl, fun q hq => write_slot_ne _ k ?_,
    Set.subset_insert k _, fun q hq => write_slot_ne _ k (hset q hq),
    fun _ => invF_of_valid hgw.1 hgw.2⟩, fun _ => hgw.2⟩
  rintro rfl
  exact ho (Option.some_injective _ (hq.symm.trans hh.1))

section Fine

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set St)] [SyncSteps C St]

/-- Taking the root's lock: from holding none, it ends holding only the root's. -/
theorem lockRootW_rg (i k : ℕ) :
    Comp.RGPTriple (RelyFW i) (GuarFW i) (WPreF i) (lockAtW realLens i [] : Comp C Unit)
      fun _ => {s | PreW i k [] s} := by
  unfold lockAtW tryLockAtW atomicOn
  rg_vcgen [fun _ _ => rgp (RelyFW i) (GuarFW i) {x | x.1 ∈ WPreF i → PreW i k [] x.2}]
  case step =>
    intro s
    refine ⟨fun a y h => ?_, fun y _ => tryLockW_guar i [] y⟩
    obtain ⟨n, hsn, ha, hny⟩ := mem_atomicOn_rel (f := fun t : Tree =>
      if t.lock [] = none then
        (true, { t with lock := Function.update t.lock [] (some (.writer i)) })
      else (false, t)) h.2
    by_cases hn : n.real.lock [] = none
    · simp only [hn, ite_true] at ha hny
      subst ha
      refine ⟨fun _ hs => ?_, fun h => absurd rfl h⟩
      obtain ⟨hg, hv, hh⟩ := wpreF_rely hsn hs
      refine preW_rely (s := { n with real := { n.real with
        lock := (Function.update n.real.lock [] (some (.writer i))) } })
        ⟨hg.congr rfl rfl, allValid_congr hv rfl rfl, ⟨by simp, fun q hq e => ?_⟩,
        toward_root _ k⟩ hny
      exact hh q (by simpa [Function.update_of_ne hq] using e)
    · simp only [hn, ite_false] at ha hny
      subst ha
      exact ⟨fun h => absurd h (by simp), fun _ y₁ ⟨_, hc⟩ hs => hc
        (wpreF_rely hny (wpreF_rely hsn hs))⟩
  case vc =>
    intro s hs y ⟨_, hc⟩
    exact hc hs

/-- Holding the slot at the end of the key's way, write the key and finish it. -/
theorem writeF_rg (i k : ℕ) (p : Path) :
    Comp.RGPTriple (RelyFW i) (GuarFW i) {s | AtEmpty i k p s}
      (finishStep k p : Comp C Unit) fun _ => {s | DoneAt i k p s} := by
  unfold finishStep
  rg_vcgen
  intro s hs
  refine ⟨fun a y h => ?_, fun y hy => write_guarFW (atEmpty_rely hs hy)⟩
  obtain ⟨n, hsn, -, hny⟩ := mem_atomic_rel (f := fun s : St => ((), finishAt s p k)) h.2
  have hn := atEmpty_rely hs hsn
  obtain ⟨⟨hg, hv, hh, ht⟩, hp⟩ := hn
  have hgw := good_write hg hv hp ht
  rw [finishAt_of_none hp] at hgw hny
  exact doneAt_rely ⟨hgw.1, hgw.2, hh, Set.mem_insert k _⟩ hny

/-- Release the slot held, the key finished. -/
theorem unlockF_rg (i k : ℕ) (p : Path) :
    Comp.RGPTriple (RelyFW i) (GuarFW i) {s | DoneAt i k p s}
      (unlockAtW realLens i p : Comp C Unit) fun _ => {s | s ∈ WPreF i ∧ k ∈ s.ghost} := by
  unfold unlockAtW atomicOn
  rg_vcgen
  intro s hs
  refine ⟨fun a y h => ?_, fun y _ => unlockW_guar i p y⟩
  obtain ⟨n, hsn, -, hny⟩ := mem_atomicOn_rel (f := fun t : Tree => ((),
    if t.lock p = some (.writer i) then { t with lock := Function.update t.lock p none }
    else t)) h.2
  obtain ⟨hg, hv, hh, hk⟩ := doneAt_rely hs hsn
  simp only [hh.1, ite_true] at hny
  have hpre : { n with real := { n.real with lock := (Function.update n.real.lock p none) } } ∈
      WPreF i := ⟨hg.congr rfl rfl, allValid_congr hv rfl rfl, fun q e => by
    by_cases hq : q = p
    · subst hq
      simp at e
    · exact hh.2 q hq (by simpa [Function.update_of_ne hq] using e)⟩
  exact ⟨wpreF_rely hny hpre, (hny.1 hpre.2.1).2.2.1 hk⟩

/-- **A fine-grained writer.** Writer `i` inserts `k` hand over hand, keeping to what the
searcher and the other writers rely on; when it is done, `k` is finished. -/
theorem insertF_rg (i k : ℕ) :
    Comp.RGPTriple (RelyFW i) (GuarFW i) (WPreF i)
      (insertF realLens (finishStep k) i k : Comp C Unit)
      fun _ => {s | s ∈ WPreF i ∧ k ∈ s.ghost} := by
  unfold insertF
  refine Comp.RGPTriple.bind (lockRootW_rg i k) fun _ => ?_
  refine Comp.RGPTriple.bind (walkW_rg i k) fun r => ?_
  cases hr : r.2
  · simp only [ite_true]
    exact Comp.RGPTriple.bind (rgp_pre (writeF_rg i k r.1)
      fun s hs => ⟨⟨hs.1, hs.2.1, hs.2.2.1, (hs.2.2.2.2 hr).2⟩, (hs.2.2.2.2 hr).1⟩)
      fun _ => unlockF_rg i k r.1
  · simp only [Bool.true_eq_false, ite_false]
    exact rgp_pre (unlockF_rg i k r.1) fun s hs => ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1 hr⟩

end Fine

/-- What the fine-grained writers `ws` rely on: what each of them does. -/
def RelyFWs (ws : List (ℕ × ℕ)) : Set (St × St) := {x | ∀ w ∈ ws, x ∈ RelyFW w.1}

/-- What the fine-grained writers `ws` guarantee. -/
def GuarFWs (ws : List (ℕ × ℕ)) : Set (St × St) :=
  {x | AllValid x.1 → ∀ o, (∀ w ∈ ws, o ≠ .writer w.1) → x ∈ RelyFo o} ∩ KeepsValid

/-- The fine-grained writers `ws` may start. -/
def WPreFs (ws : List (ℕ × ℕ)) : Set St :=
  {s | Good s ∧ AllValid s ∧ ∀ w ∈ ws, HoldsNoneW w.1 s}

section FineSystem

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set St)] [SyncSteps C St]

/-- **Fine-grained writers side by side**, with distinct names. -/
theorem togetherF_rg (ws : List (ℕ × ℕ)) (hnd : (ws.map Prod.fst).Nodup) :
    Comp.RGPTriple (RelyFWs ws) (GuarFWs ws) (WPreFs ws)
      (together (fun i k => insertF realLens (finishStep k) i k : ℕ → ℕ → Comp C Unit) ws)
      fun _ => {s | s ∈ WPreFs ws ∧ ∀ w ∈ ws, w.2 ∈ s.ghost} := by
  induction ws with
  | nil => exact rgp_pure fun s hs => ⟨hs, by simp⟩
  | cons w ws ih =>
    obtain ⟨i, k⟩ := w
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    obtain ⟨hi, hnd⟩ := hnd
    have hne : ∀ w ∈ ws, i ≠ w.1 := fun w hw e => hi ⟨w, hw, e.symm⟩
    refine Comp.RGPTriple.bind (rgp_pre (Comp.RGPTriple.par (insertF_rg i k) (ih hnd) ?_ ?_ ?_)
      fun s hs => ⟨⟨hs.1, hs.2.1, hs.2.2 _ List.mem_cons_self⟩,
        ⟨hs.1, hs.2.1, fun w hw => hs.2.2 w (List.mem_cons_of_mem _ hw)⟩⟩) fun _ => ?_
    · rintro x (hx | hx)
      · exact hx _ List.mem_cons_self
      · exact ⟨fun hv => hx.1 hv _ fun w hw => by simpa using hne w hw, hx.2⟩
    · rintro x (hx | hx) w hw
      · exact hx w (List.mem_cons_of_mem _ hw)
      · exact guarFW_sub_relyFW (hne w hw) hx
    · rintro x (hx | hx)
      · exact ⟨fun hv o ho => hx.1 hv o (ho _ List.mem_cons_self), hx.2⟩
      · exact ⟨fun hv o ho => hx.1 hv o fun w hw => ho w (List.mem_cons_of_mem _ hw), hx.2⟩
    · refine rgp_pure fun s ⟨⟨hs, hk⟩, hs', hks⟩ => ⟨⟨hs.1, hs.2.1, ?_⟩, ?_⟩
      · rintro w (_ | ⟨_, hw⟩)
        · exact hs.2.2
        · exact hs'.2.2 w hw
      · rintro w (_ | ⟨_, hw⟩)
        · exact hk
        · exact hks w hw

/-- The fine-grained searcher, from states with nothing half written, needs its rely only from
such states. -/
theorem fine_rg_valid (k : ℕ) (G : Set ℕ) :
    Comp.RGPTriple RelyFv GuarF {s | (InvF s ∧ HoldsNone s ∧ G ⊆ s.ghost) ∧ AllValid s}
      (fine realLens k : Comp C Bool) fun r => {s | PostF k G r s} := by
  refine Comp.RGPTriple.restrict (S := {s | AllValid s}) (r' := RelyF ∩ KeepsValid) (g' := GuarF)
    (fun _ hs => hs.2) ?_ (fun x hx h => ⟨hx.1 h, hx.2⟩) (fun _ hx _ => hx) ?_
  · rintro x (hx | ⟨hsl, hgh, -⟩) h
    · exact hx.2 h
    · exact allValid_congr h hsl hgh
  · exact rgp_pre ((fine_rg k G).mono_rg Set.inter_subset_left subset_rfl) fun _ hs => hs.1

/-- **The fine-grained system**: the searcher beside writers with distinct names, nothing else
running. -/
theorem fine_system_rg (k : ℕ) (G : Set ℕ) (ws : List (ℕ × ℕ))
    (hnd : (ws.map Prod.fst).Nodup) :
    Comp.RGPTriple ∅ Set.univ
      ({s | (InvF s ∧ HoldsNone s ∧ G ⊆ s.ghost) ∧ AllValid s} ∩ WPreFs ws)
      (Comp.par (fine realLens k)
        (together (fun i k => insertF realLens (finishStep k) i k) ws) : Comp C (Bool × Unit))
      fun b => {s | PostF k G b.1 s} ∩ {s | s ∈ WPreFs ws ∧ ∀ w ∈ ws, w.2 ∈ s.ghost} :=
  Comp.RGPTriple.par (fine_rg_valid k G) (togetherF_rg ws hnd)
    (Set.union_subset (Set.empty_subset _)
      fun _ hx => ⟨fun hv => hx.1 hv .me fun _ _ => by simp, hx.2⟩)
    (Set.union_subset (Set.empty_subset _) fun _ hx w _ => guarF_sub_relyFW w.1 hx)
    (Set.subset_univ _)

end FineSystem

/-! ## The real writers, and the whole system with the ghost hidden

The real writer is `insertC (wholeLens Tree) (writeAt (wholeLens Tree) k) i k`, over the real state
alone. Run on the proofs' state, its steps keep the ghost set unless they change a slot, which
finishes its key (`onStW`). Then it refines the writer the proofs are about (`map_insertC_le`),
and the searcher beside writers, ghost hidden, is a specification over the real state alone
(`coarse_system_tree`). -/

section Real

universe u

open Classical

variable {K : Type → Type u} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K] [∀ σ, GuarSeq (K σ) σ]

/-- A writer's step on the proofs' state: the ghost set is kept, unless the step changes a slot,
which finishes the writer's key `k`. -/
def FinishK (k : ℕ) : Set (St × St) :=
  {x | x.2.ghost = if x.2.real.slot = x.1.real.slot then x.1.ghost else insert k x.1.ghost}

variable (K) in
/-- Run a writer of `k` over the real state on the proofs' state. -/
noncomputable def onStW (k : ℕ) : SeqHom (K Tree) (K St) := keep St.real (FinishK k)

theorem finishK_diag (k : ℕ) :
    FinishK k ∩ relPre St.real (Set.diagonal Tree) ⊆ Set.diagonal St := by
  rintro ⟨⟨t, g⟩, ⟨t', g'⟩⟩ ⟨hg, ht⟩
  change t = t' at ht
  subst ht
  change g' = if t.slot = t.slot then g else insert k g at hg
  simp only [ite_true] at hg
  subst hg
  rfl

/-- A step that changes no slot, run on the proofs' state: the step that changes the real part
alike and keeps the ghost set. -/
theorem mapW_atomic_le {k : ℕ} {β : Type} {f : Tree → β × Tree} {f' : St → β × St}
    (hslot : ∀ t, (f t).2.slot = t.slot)
    (hf : ∀ s, f' s = ((f s.real).1, { s with real := (f s.real).2 })) :
    Comp.map (onStW K k) (Comp.atomic f) ≤ Comp.atomic f' := by
  refine map_keep_atomic_le _ _ (finishK_diag k) fun x hx a h => ?_
  obtain ⟨⟨t, g⟩, ⟨t', g'⟩⟩ := x
  simp only at h
  change g' = if t'.slot = t.slot then g else insert k g at hx
  have ht' : t' = (f t).2 := by rw [h]
  rw [ht', hslot] at hx
  simp only [ite_true] at hx
  subst hx
  rw [hf]
  simp only
  rw [h]

/-- The write, run on the proofs' state, finishes the key. -/
theorem mapW_write_le (k : ℕ) (p : Path) :
    Comp.map (onStW K k) (writeAt (wholeLens Tree) k p) ≤ (finishStep k p : Comp (K St) Unit) := by
  unfold writeAt atomicOn finishStep
  refine map_keep_atomic_le _ _ (finishK_diag k) fun x hx a h => ?_
  obtain ⟨⟨t, g⟩, ⟨t', g'⟩⟩ := x
  change ((), t.write p k) = (a, t') at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  change g' = if (t.write p k).slot = t.slot then g else insert k g at hx
  have hiff : (t.write p k).slot = t.slot ↔ t.slot p = some k := by
    simp only [Tree.write]
    exact Function.update_eq_self_iff.trans eq_comm
  change ((), finishAt ⟨t, g⟩ p k) = ((), ⟨t.write p k, g'⟩)
  rw [hx]
  by_cases hp : t.slot p = some k
  · simp [finishAt, hp, hiff.mpr hp]
  · have hne : (t.write p k).slot ≠ t.slot := fun e => hp (hiff.mp e)
    simp [finishAt, hp, hne]

/-- The real writer, run on the proofs' state, refines the writer the proofs are about. -/
theorem map_insertC_le (i k : ℕ) :
    Comp.map (onStW K k) (insertC (wholeLens Tree) (writeAt (wholeLens Tree) k) i k) ≤
      insertC realLens (finishStep k) i k := by
  unfold insertC lockGW tryGLockW findSlot readSlot unlockG
  comp_map_le
  all_goals first
    | exact mapW_write_le (K := K) k _
    | exact mapW_atomic_le (K := K) (fun _ => rfl) fun _ => rfl
    | exact mapW_atomic_le (K := K) (fun t => by dsimp only; split <;> rfl) fun _ => rfl

/-- The real writers side by side, each run on the proofs' state. -/
noncomputable def realWriters (ws : List (ℕ × ℕ)) : Comp (K St) Unit :=
  together (fun i k => Comp.map (onStW K k)
    (insertC (wholeLens Tree) (writeAt (wholeLens Tree) k) i k)) ws

/-- Every writer's key is in the real tree. -/
def Inserted (ws : List (ℕ × ℕ)) : Set Tree := {t | ∀ w ∈ ws, w.2 ∈ keys t.slot}

/-- **The coarse-grained system, ghost hidden.** The real searcher beside real writers with
distinct names, nothing else running: what is seen of the real state is a specification over it
alone, in which the search answers rightly of the real tree and every writer's key is in it at
the end. -/
theorem coarse_system_tree (k : ℕ) (G : Set ℕ) (ws : List (ℕ × ℕ))
    (hnd : (ws.map Prod.fst).Nodup) :
    ImplementsCE realLens ∅ ({s | InvC s ∧ s.real.glock ≠ some .me ∧ G ⊆ s.ghost} ∩ WPreCs ws)
      (Comp.par (Comp.map (onSt K) (coarse (wholeLens Tree) k)) (realWriters ws))
      (wholeLens Tree) (Presheaf.relImg St.real ∅) Set.univ
      (realSpec K Set.univ fun b => TreeAnswer k G b.1 ∩ Inserted ws) :=
  hide_ghost ((coarse_system_rg k G ws hnd).of_le
      (Comp.par_mono (map_coarse_le k) (together_mono (fun i k => map_insertC_le i k) ws)))
    fun _ _ hs => ⟨⟨fun hr => hs.1.1.1.complete k (hs.1.2.2.1 hr), hs.1.2.2.2⟩,
      fun w hw => hs.2.1.1.complete w.2 (hs.2.2 w hw)⟩

/-- The real fine-grained writer, run on the proofs' state, refines the writer the proofs are
about. -/
theorem map_insertF_le (i k : ℕ) :
    Comp.map (onStW K k) (insertF (wholeLens Tree) (writeAt (wholeLens Tree) k) i k) ≤
      insertF realLens (finishStep k) i k := by
  unfold insertF lockAtW tryLockAtW walkW readSlot unlockAtW
  comp_map_le
  all_goals first
    | exact mapW_write_le (K := K) k _
    | exact mapW_atomic_le (K := K) (fun _ => rfl) fun _ => rfl
    | exact mapW_atomic_le (K := K) (fun t => by dsimp only; split <;> rfl) fun _ => rfl

/-- The real fine-grained writers side by side, each run on the proofs' state. -/
noncomputable def realWritersF (ws : List (ℕ × ℕ)) : Comp (K St) Unit :=
  together (fun i k => Comp.map (onStW K k)
    (insertF (wholeLens Tree) (writeAt (wholeLens Tree) k) i k)) ws

/-- **The fine-grained system, ghost hidden.** -/
theorem fine_system_tree (k : ℕ) (G : Set ℕ) (ws : List (ℕ × ℕ))
    (hnd : (ws.map Prod.fst).Nodup) :
    ImplementsCE realLens ∅
      ({s | (InvF s ∧ HoldsNone s ∧ G ⊆ s.ghost) ∧ AllValid s} ∩ WPreFs ws)
      (Comp.par (Comp.map (onSt K) (fine (wholeLens Tree) k)) (realWritersF ws))
      (wholeLens Tree) (Presheaf.relImg St.real ∅) Set.univ
      (realSpec K Set.univ fun b => TreeAnswer k G b.1 ∩ Inserted ws) :=
  hide_ghost ((fine_system_rg k G ws hnd).of_le
      (Comp.par_mono (map_fine_le k) (together_mono (fun i k => map_insertF_le i k) ws)))
    fun _ _ hs => ⟨⟨fun hr => hs.1.1.1.complete k (hs.1.2.2.1 hr), hs.1.2.2.2⟩,
      fun w hw => hs.2.1.1.complete w.2 (hs.2.2 w hw)⟩

/-- In the model of runs. -/
example (k : ℕ) (G : Set ℕ) (ws : List (ℕ × ℕ)) (hnd : (ws.map Prod.fst).Nodup) :=
  coarse_system_tree (K := fun σ => Obs.Cmd (Obs.Flagged.fails (Obs.Runs σ Obs.Agent))) k G ws hnd

example (k : ℕ) (G : Set ℕ) (ws : List (ℕ × ℕ)) (hnd : (ws.map Prod.fst).Nodup) :=
  fine_system_tree (K := fun σ => Obs.Cmd (Obs.Flagged.fails (Obs.Runs σ Obs.Agent))) k G ws hnd

end Real

end Showcase.TreeSearch
