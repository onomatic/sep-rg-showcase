import RGAlgebra

/-!
# 13. A bounded buffer implements a queue, producer and consumer in parallel

A producer and a consumer share a buffer: slots, a head and a tail, the items waiting between
them. Forever, the producer enqueues its input once the buffer is not full, and the consumer
dequeues into its output once there is something to take; until then each waits, having no step
to take. Clients see only the input and output cells (the lenses `ioC`, `ioA`). The threads are
programs, Lean's `repeat` loops over `Comp`.

The specification is the same pair of threads over a plain list: enqueue while shorter than the
capacity, dequeue the head. The statement is `Implements` of the two pairs' runs (`Comp.run`, the
command a program is): whatever clients see of the buffer's pair of threads, from an empty
buffer, they see of the queue's pair, from an empty queue. Nothing in it mentions how the two are
related.

The proof is one call, `dr_vcgen sim Win using Set.univ, enqC ∪ deqC`: the coupling is that the
queue is the window between the head and the tail, and each thread's steps are among the
enqueues and dequeues. The tactic reduces the programs to commands, a `repeat` loop to `iter`
of its body (`Comp.run_forIn_unit`), splits the parallel composition thread by thread, steps
through the loops, checks each thread's guarantee, and leaves what is about the data alone:

* `full_iff`: the two programs' checks agree, as the window is as long as the queue;
* `enq_step`, `deq_step`: a step of the buffer, between coupled states, is a step of the queue;
* `buf_sim`: a step of the buffer from a coupled state reaches one coupled again;
* `buf_init`: an empty buffer is coupled to the empty queue.

They come from two facts about the window: enqueueing appends the input (`window_enq`), and
dequeueing takes the head (`window_deq`).

The slots are numbered without bound, so the head and the tail only grow. A ring of `cap` slots,
indexed modulo `cap`, would change the window and its two lemmas, not the rest.
-/

namespace Showcase.BoundedBuffer

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Optics

variable {K : Type → Type} [∀ σ, RelyGuaranteeAlgebra (K σ)] [∀ σ, Tests (K σ) (Set σ)]
  [∀ σ, SyncSteps (K σ) σ] [Presheaf K] [∀ σ, InfiniteSync (K σ) σ] [∀ σ, Subsystems (K σ) σ]

/-- The concrete buffer: an array of slots, the queue between the head and the tail; and what
clients see, a cell for the next input and one for the last output. -/
structure BufC where
  slots : ℕ → ℕ
  hd : ℕ
  tl : ℕ
  io : ℕ × ℕ

/-- The abstract queue. -/
structure BufA where
  q : List ℕ
  io : ℕ × ℕ

instance : Nonempty BufC := ⟨⟨fun _ => 0, 0, 0, (0, 0)⟩⟩
instance : Nonempty BufA := ⟨⟨[], (0, 0)⟩⟩

def ioC : LawfulLens BufC (ℕ × ℕ) where
  get s := s.io
  set s v := { s with io := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

def ioA : LawfulLens BufA (ℕ × ℕ) where
  get s := s.io
  set s v := { s with io := v }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- The slots between the head and the tail, in order. -/
def window (c : BufC) : List ℕ := (List.range (c.tl - c.hd)).map fun i => c.slots (c.hd + i)

/-- The coupling: the queue is the window. -/
def Win : Set (BufC × BufA) := {x | x.1.hd ≤ x.1.tl ∧ x.2.q = window x.1}

/-- Enqueue the input at the tail. -/
def enqC : Set (BufC × BufC) :=
  {x | x.2 = { x.1 with slots := Function.update x.1.slots x.1.tl x.1.io.1, tl := x.1.tl + 1 }}

/-- Dequeue from the head into the output, once there is something. -/
def deqC : Set (BufC × BufC) :=
  {x | x.1.hd < x.1.tl ∧ x.2 = { x.1 with hd := x.1.hd + 1, io := (x.1.io.1, x.1.slots x.1.hd) }}

def enqA : Set (BufA × BufA) := {x | x.2 = { x.1 with q := x.1.q ++ [x.1.io.1] }}

def deqA : Set (BufA × BufA) :=
  {x | ∃ v rest, x.1.q = v :: rest ∧ x.2 = { q := rest, io := (x.1.io.1, v) }}

/-- The producer: forever, once not full, enqueue. -/
noncomputable def producerC (cap : ℕ) : Comp (K BufC) Unit := do
  repeat
    Comp.cmd (assert {c | c.tl - c.hd < cap})
    Comp.cmd (atom enqC Set.univ)

/-- The consumer: forever, dequeue, once there is something. -/
noncomputable def consumerC : Comp (K BufC) Unit := do
  repeat
    Comp.cmd (atom deqC Set.univ)

noncomputable def producerA (cap : ℕ) : Comp (K BufA) Unit := do
  repeat
    Comp.cmd (assert {a | a.q.length < cap})
    Comp.cmd (atom enqA Set.univ)

noncomputable def consumerA : Comp (K BufA) Unit := do
  repeat
    Comp.cmd (atom deqA Set.univ)

/-! ### The window -/

/-- Enqueueing appends to the window. -/
theorem window_enq (c : BufC) (h : c.hd ≤ c.tl) (v : ℕ) :
    window { c with slots := Function.update c.slots c.tl v, tl := c.tl + 1 } =
      window c ++ [v] := by
  simp only [window]
  rw [show c.tl + 1 - c.hd = (c.tl - c.hd) + 1 by omega, List.range_succ, List.map_append,
    List.map_singleton]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    exact Function.update_of_ne (by omega) _ _
  · rw [show c.hd + (c.tl - c.hd) = c.tl by omega, Function.update_self]

/-- Dequeueing takes the head of the window. -/
theorem window_deq (c : BufC) (h : c.hd < c.tl) (o : ℕ × ℕ) :
    window c = c.slots c.hd :: window { c with hd := c.hd + 1, io := o } := by
  simp only [window]
  rw [show c.tl - c.hd = (c.tl - (c.hd + 1)) + 1 by omega, List.range_succ_eq_map, List.map_cons,
    List.map_map, Nat.add_zero]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  change c.slots (c.hd + (i + 1)) = c.slots (c.hd + 1 + i)
  congr 1
  omega

/-! ### What the refinement asks -/

/-- The checks fail together: the window is as long as the queue. -/
theorem full_iff (cap : ℕ) : ∀ (c : BufC) (a : BufA), (c, a) ∈ Win ∧ ioC.get c = ioA.get a →
    a.q.length < cap → c.tl - c.hd < cap := by
  rintro c a ⟨⟨-, hq⟩, -⟩ hl
  rwa [hq, window, List.length_map, List.length_range] at hl

/-- Enqueueing the concrete buffer enqueues the queue. -/
theorem enq_step : ∀ (c : BufC) (a : BufA) (c' : BufC) (a' : BufA),
    (c, c') ∈ enqC ∧ ((c, a) ∈ Win ∧ ioC.get c = ioA.get a) ∧ (c', a') ∈ Win ∧
      ioC.get c' = ioA.get a' → (a, a') ∈ enqA := by
  rintro c a c' ⟨q', io'⟩ ⟨hc, ⟨⟨hle, hq⟩, hio⟩, ⟨-, hq'⟩, hio'⟩
  replace hc : c' = { c with slots := Function.update c.slots c.tl c.io.1, tl := c.tl + 1 } := hc
  subst hc
  change (⟨q', io'⟩ : BufA) = { a with q := a.q ++ [a.io.1] }
  change q' = _ at hq'
  change c.io = io' at hio'
  change c.io = a.io at hio
  rw [hq', window_enq c hle, hq, ← hio', hio]

/-- Dequeueing the concrete buffer dequeues the queue. -/
theorem deq_step : ∀ (c : BufC) (a : BufA) (c' : BufC) (a' : BufA),
    (c, c') ∈ deqC ∧ ((c, a) ∈ Win ∧ ioC.get c = ioA.get a) ∧ (c', a') ∈ Win ∧
      ioC.get c' = ioA.get a' → (a, a') ∈ deqA := by
  rintro c a c' ⟨q', io'⟩ ⟨⟨hlt, hc⟩, ⟨⟨-, hq⟩, hio⟩, ⟨-, hq'⟩, hio'⟩
  replace hc : c' = { c with hd := c.hd + 1, io := (c.io.1, c.slots c.hd) } := hc
  subst hc
  change c.hd < c.tl at hlt
  change a.q = window c at hq
  change q' = window { c with hd := c.hd + 1, io := (c.io.1, c.slots c.hd) } at hq'
  change (c.io.1, c.slots c.hd) = io' at hio'
  change c.io = a.io at hio
  refine ⟨c.slots c.hd, q', ?_, ?_⟩
  · rw [hq, hq', window_deq c hlt]
  · rw [← hio', hio]

/-- The simulation: the queue is the window of the new buffer. -/
theorem buf_sim : ∀ (c : BufC) (a : BufA) (c' : BufC), (c, a) ∈ Win →
    ioC.get c = ioA.get a → (c, c') ∈ enqC ∨ (c, c') ∈ deqC →
      ∃ a', (c', a') ∈ Win ∧ ioC.get c' = ioA.get a' := by
  rintro c a c' ⟨hle, -⟩ - (hc | ⟨hlt, hc⟩)
  · replace hc : c' = { c with slots := Function.update c.slots c.tl c.io.1, tl := c.tl + 1 } := hc
    subst hc
    exact ⟨⟨window _, c.io⟩, ⟨Nat.le_succ_of_le hle, rfl⟩, rfl⟩
  · replace hc : c' = { c with hd := c.hd + 1, io := (c.io.1, c.slots c.hd) } := hc
    subst hc
    exact ⟨⟨window _, _⟩, ⟨hlt, rfl⟩, rfl⟩

/-- Initially the buffer is empty, and so is the queue. -/
theorem buf_init : ∀ (c : BufC), c.hd = 0 ∧ c.tl = 0 →
    ∃ a, a.q = [] ∧ (c, a) ∈ Win ∧ ioC.get c = ioA.get a := by
  rintro c ⟨h₁, h₂⟩
  refine ⟨⟨[], c.io⟩, rfl, ⟨show c.hd ≤ c.tl by omega, ?_⟩, rfl⟩
  change [] = window c
  rw [window, h₁, h₂]
  rfl

open TwoThreadAlgebra in
/-- **A bounded buffer, producer and consumer in parallel, implements a queue.** -/
theorem buffer_implements (cap : ℕ) [∀ σ, ImmediateAborts (K σ)] {D : Type}
    [TwoThreadAlgebra D (BufC × BufA)] [ParSpan (K (BufC × BufA)) (BufC × BufA) D]
    [ParSpanLaws (K (BufC × BufA)) (BufC × BufA) D] :
    Implements ioC {c | c.hd = 0 ∧ c.tl = 0} (Comp.par (producerC cap) consumerC : Comp (K BufC) _).run
      ioA {a | a.q = []} (Comp.par (producerA cap) consumerA : Comp (K BufA) _).run := by
  dr_vcgen sim Win using Set.univ, enqC ∪ deqC
  case hinit => exact buf_init
  case hsim => exact buf_sim
  all_goals first | exact full_iff cap | exact enq_step | exact deq_step

end Showcase.BoundedBuffer
