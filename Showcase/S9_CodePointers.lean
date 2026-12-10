import RGAlgebra
import SepRG

/-!
# 9. Code in the heap: function pointers and Landin's knot

Can a logic without step-indexing verify programs that keep code in memory and jump through
pointers to it, even when the code recurses through those pointers? Iris does it with an
invariant containing a weakest precondition ("`p` holds some code `c`, and `wp c {…}`"), which
mentions programs inside an assertion, and it needs the later modality to make that well defined.
Here the same reasoning is an ordinary loop invariant of the machine that fetches and runs code.
What is fixed in advance is a *set of codes* `K` that the pointer may hold, and each code in `K`
is checked once, against an obligation that mentions `K`. Since `K` is given, not defined by
that obligation, there is no recursive equation to solve.

* **The machine** has two registers, `n` and `acc`, and a heap whose cells hold numbers or code.
  A code is a block of instructions ending in `halt` or `jmp a`, a jump to whatever code cell
  `a` holds at that moment: a call through a function pointer. These calls are tail calls; a call
  that returns would jump through a stored return address in the same way. Jumping to a number
  faults (an assertion that fails), and the proofs show it never happens.
* **The fetch–execute loop** (`runFrom`) is the only loop in the semantics, and `runFrom_triple`
  is its rule. Fix `K`, an invariant `J k` indexed by a bound `k`, and a postcondition `Q`. If
  every code of `K`, started where `J k` holds and `p` holds a code of `K`, either halts in `Q` or
  jumps through `p` where `J` holds at a smaller bound and `p` still holds a code of `K`, then
  running from `p` ends in `Q`. The codes may change what `p` holds, and so may the environment;
  only membership of `K` is asked.
* **Landin's knot** is recursion with no recursive definition. `knot` stores the factorial's
  body at `p` and jumps there; the body recurses only by jumping through `p`.
* **Hot-swapping**: another thread may install at `p`, at any moment, either the body or a
  version unrolled to do two rounds at once. The rely says exactly that (`Installs`). Both
  versions are checked against the obligation, and the knot is proved beside a thread that
  installs the unrolled version.

The triples are total (`Comp.RGTriple`): the program also halts.

Everything is proved by `rg_vcgen`, the rule for the fetch–execute loop included. Computing
preconditions backwards, it never runs the code fetched, which depends on the state and is not
known: it takes it by its specification, a hypothesis of the rule, with its premise `c ∈ K`
asserted first, and the loop by a bound kept as ghost state. What is left is that `p` holds a
code of `K` when fetched, and that the bound goes down. The rule is stated twice: with sets of
states, which the knot below uses, and in separation logic (`runFrom_sl`), proved by the same
tactic from the same kind of hypothesis.

What this approach does not cover is a set of acceptable codes that must be *defined* by the
specification in terms of itself, with the set occurring negatively (in a precondition). Examples
are semantic types of functions that take functions of the same type, and propositions stored
in the heap. That is where Iris's step-indexing earns its keep (see `Iris.md`).
-/

namespace Showcase.CodePointers

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra SepRG SepAlg Optics

/-! ### The machine -/

/-- A block of code: instructions, ending in `halt` or a jump through a pointer. -/
inductive Code where
  | halt
  /-- Jump to the code that cell `a` holds. -/
  | jmp (a : ℕ)
  /-- `acc := acc * n`. -/
  | mul (k : Code)
  /-- `n := n - 1`. -/
  | dec (k : Code)
  /-- If `n = 0`, then `t`, else `e`. -/
  | ifz (t e : Code)
  /-- Store the code `c` at cell `a`. -/
  | store (a : ℕ) (c : Code) (k : Code)

/-- A heap cell holds a number or code. -/
inductive Val where
  | num (n : ℕ)
  | code (c : Code)
  deriving Nonempty

structure Mach where
  n : ℕ
  acc : ℕ
  mem : ℕ → Val

abbrev nL : LawfulLens Mach ℕ :=
  { get := Mach.n, set := fun s v => { s with n := v },
    get_set := fun _ _ => rfl, set_get := fun _ => rfl, set_set := fun _ _ _ => rfl }

abbrev accL : LawfulLens Mach ℕ :=
  { get := Mach.acc, set := fun s v => { s with acc := v },
    get_set := fun _ _ => rfl, set_get := fun _ => rfl, set_set := fun _ _ _ => rfl }

abbrev memL : LawfulLens Mach (ℕ → Val) :=
  { get := Mach.mem, set := fun s v => { s with mem := v },
    get_set := fun _ _ => rfl, set_get := fun _ => rfl, set_set := fun _ _ _ => rfl }

/-- Cell `a` of the heap. -/
abbrev cell (a : ℕ) : LawfulLens Mach Val := lensComp memL (funLens a)

variable {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set Mach)] [SyncSteps C Mach]

/-- Run a block, each instruction one step of the program, to where it halts (`none`) or jumps
(`some a`). -/
noncomputable def exec : Code → Comp C (Option ℕ)
  | .halt => pure none
  | .jmp a => pure (some a)
  | .mul k => do
    let n ← load nL
    storeWith accL (· * n)
    exec k
  | .dec k => do
    storeWith nL (· - 1)
    exec k
  | .ifz t e => do
    if (← load nL) = 0 then exec t else exec e
  | .store a c k => do
    store (cell a) (.code c)
    exec k

/- So that `rg_vcgen` runs a block it knows by its equations. -/
attribute [rg_unfold] exec

/-- The fetch–execute loop, from the code at `a₀`: fetch the code a cell holds, run it, and
follow its jump. -/
noncomputable def runFrom (a₀ : ℕ) : Comp C Unit := do
  let mut a := a₀
  repeat
    match ← load (cell a) with
    | .code c =>
      match ← exec c with
      | none => break
      | some a' => a := a'
    | .num _ => Comp.assertion ∅

/-- Run a block, then follow its jumps. -/
noncomputable def run (c : Code) : Comp C Unit := do
  match ← exec c with
  | none => pure ()
  | some a => runFrom a

/-! ### The rule for code pointers -/

/-- Cell `p` holds a code of `K`. -/
def PointsInto (K : Set Code) (p : ℕ) : Set Mach := {s | ∃ c ∈ K, s.mem p = .code c}

variable {r g : Set (Mach × Mach)}

/-- Running from the code at `p`: if every code of `K` halts in `Q`, or jumps through `p` with the
invariant at a smaller bound and `p` still holding a code of `K`, then so does the machine. The
obligation on `K` mentions `K`, but `K` is fixed: it is checked of each member, not solved for.

By `rg_vcgen`, which never runs a code it does not know: the code fetched is taken by its
specification, the hypothesis `hK`, with its premise `c ∈ K` asserted first; and the loop by its
specification from a state at some bound, the bound kept as ghost state (`Comp.GhostBound`). What
is left is that the cell `p` holds a code of `K` when fetched, and that the bound goes down. -/
theorem runFrom_triple (K : Set Code) (p : ℕ) (J : ℕ → Set Mach) (Q : Set Mach)
    (hK : ∀ c ∈ K, (exec c : Comp C (Option ℕ)) ≤ Comp.spec fun res => rgt r g
      {x | ∀ k, x.1 ∈ J k ∩ PointsInto K p → x.2 ∈ match res with
        | none => Q
        | some a => {_s | a = p} ∩ ⋃ n, ⋃ (_ : n < k), J n ∩ PointsInto K p}) :
    Comp.RGTriple r g (⋃ k, J k ∩ PointsInto K p) (runFrom p : Comp C Unit) fun _ => Q := by
  -- The rest of the loop ends in `Q`, from the address `p` with the invariant at some bound.
  rg_vcgen [(fun _ _ => rgt r g {x | x.2 ∈ Q}, ⟨fun k a => {_s | a = p} ∩ (J k ∩ PointsInto K p)⟩)]
  case vc => exact fun s hs => ⟨hs, fun _ h => h.2⟩
  case step =>
    -- `p` holds a code of `K`: it is the one fetched, and it lands at a smaller bound.
    rintro s ⟨rfl, hJ, c, hc, hs⟩
    rw [show (cell b).get s = .code c from hs]
    refine ⟨hc, fun res y ⟨_, hy⟩ => ?_⟩
    have h := hy k ⟨hJ, c, hc, hs⟩
    cases res with
    | none => exact h
    | some a =>
      obtain ⟨rfl, h⟩ := h
      obtain ⟨n, hn, hJn⟩ := Set.mem_iUnion₂.mp h
      exact ⟨Set.mem_iUnion₂.mpr ⟨n, hn, rfl, hJn⟩, fun _ h => h.2⟩

/-! ### The rule in separation logic

The same rule with assertions. The invariant `J k` and the postcondition `Q` are assertions,
and so is "`p` holds a code of `K`" (`pointsIntoA`): some code, of `K`, at `p`. It is shared,
not owned: the environment may install another code of `K` there, so the assertion says which
codes, not which one. The obligation on `K` is a family of triples over frames for each code,
with the premise `c ∈ K`, and each member relies on the environment keeping its frame
(`frameRely`). Each part of the rule is a step of `rg_vcgen`: the code fetched is opened from
`pointsIntoA`, taken by the hypothesis with its premise asserted, and the result it jumps to
matched on, case by case. -/

open PointedResource

/-- Cell `p` holds a code of `K`, as an assertion. -/
abbrev pointsIntoA (K : Set Code) (p : ℕ) : Assertion (closedResource Mach) :=
  ⨆ c, ⌜c ∈ K⌝ * (cell p ↦ₐ .code c)

/-- Running from the code at `p`, in separation logic: if every code of `K`, from the invariant
at `k` and `p` holding a code of `K`, halts in `Q` or jumps through `p` where the invariant holds
at a smaller bound, then running from `p` ends in `Q`, beside any frame the environment keeps.
The annotation is the loop's invariant at bound `k`, with the address the loop holds, and what
holds when it breaks. -/
theorem runFrom_sl [SetRel.IsRefl r] [SetRel.IsTrans r] (K : Set Code) (p : ℕ)
    (J : ℕ → Assertion (closedResource Mach)) (Q : Assertion (closedResource Mach))
    (hK : ∀ c ∈ K, ∀ k, ∀ R, Comp.RGTriple (frameRely r R) g
      (embed (J k * pointsIntoA K p * R)) (exec c : Comp C (Option ℕ)) fun res =>
        embed ((match res with
          | none => Q
          | some a => ⌜a = p⌝ * ⨆ n, ⌜n < k⌝ * (J n * pointsIntoA K p)) * R)) :
    ∀ R, Comp.RGTriple (frameRely r R) g (embed ((⨆ k, J k * pointsIntoA K p) * R))
      (runFrom p : Comp C Unit) fun _ => embed (Q * R) := by
  unfold runFrom
  rg_vcgen [⟨fun k a => ⌜a = p⌝ * (J k * pointsIntoA K p), fun _ => Q⟩]

/-! ### Landin's knot, with hot-swapping -/

/-- The factorial's body: if `n = 0` halt, else `acc := acc * n`, `n := n - 1`, and jump through
`p`. -/
abbrev body (p : ℕ) : Code := .ifz .halt (.mul (.dec (.jmp p)))

/-- The same, unrolled to two rounds at once. -/
abbrev body₂ (p : ℕ) : Code := .ifz .halt (.mul (.dec (.ifz .halt (.mul (.dec (.jmp p))))))

/-- Tie the knot: store the body at `p`, and jump there. -/
abbrev knot (p : ℕ) : Code := .store p (body p) (.jmp p)

/-- The codes `p` may hold. -/
abbrev Bodies (p : ℕ) : Set Code := {body p, body₂ p}

/-- The invariant at bound `k`: `n` is `k - 1`, and `acc * n!` is `N!`. -/
def Fact (N k : ℕ) : Set Mach := {s | s.n + 1 = k ∧ s.acc * s.n.factorial = N.factorial}

/-- The environment may install a code of `K` at `p`, and changes nothing else. -/
def Installs (K : Set Code) (p : ℕ) : Set (Mach × Mach) :=
  {x | x.2.n = x.1.n ∧ x.2.acc = x.1.acc ∧ (∀ a ≠ p, x.2.mem a = x.1.mem a) ∧
    (x.2.mem p = x.1.mem p ∨ ∃ c ∈ K, x.2.mem p = .code c)}

instance (K : Set Code) (p : ℕ) : SetRel.IsRefl (Installs K p) :=
  ⟨fun _ => ⟨rfl, rfl, fun _ _ => rfl, .inl rfl⟩⟩

instance (K : Set Code) (p : ℕ) : SetRel.IsTrans (Installs K p) :=
  ⟨fun _ _ _ ⟨h₁, h₂, h₃, h₄⟩ ⟨h₁', h₂', h₃', h₄'⟩ => ⟨h₁'.trans h₁, h₂'.trans h₂,
    fun a ha => (h₃' a ha).trans (h₃ a ha), h₄'.elim (fun h => h ▸ h₄) .inr⟩⟩

theorem Installs.of_diagonal {K : Set Code} {p : ℕ} {x : Mach × Mach}
    (hx : x ∈ Set.diagonal Mach) : x ∈ Installs K p := by
  obtain ⟨s, t⟩ := x
  obtain rfl : s = t := hx
  exact SetRel.refl _ s

theorem Installs.pointsInto {K : Set Code} {p : ℕ} {x : Mach × Mach} (hx : x ∈ Installs K p)
    (h : x.1 ∈ PointsInto K p) : x.2 ∈ PointsInto K p :=
  hx.2.2.2.elim (fun e => by obtain ⟨c, hc, h⟩ := h; exact ⟨c, hc, e.trans h⟩) id

/-- A round of `mul` and `dec`, the environment acting around each step: the registers move as
in the round alone, and `p` still holds a code of `K`. -/
theorem Installs.round {K : Set Code} {p : ℕ} {s y y₁ y₂ y₃ : Mach}
    (hp : s ∈ PointsInto K p) (h₁ : (s, y) ∈ Installs K p)
    (h₂ : ({ y with acc := y.acc * s.n }, y₁) ∈ Installs K p) (h₃ : (y₁, y₂) ∈ Installs K p)
    (h₄ : ({ y₂ with n := y₂.n - 1 }, y₃) ∈ Installs K p) :
    y₃.n = s.n - 1 ∧ y₃.acc = s.acc * s.n ∧ y₃ ∈ PointsInto K p := by
  refine ⟨?_, ?_, Installs.pointsInto h₄ (Installs.pointsInto h₃ (Installs.pointsInto h₂
    (Installs.pointsInto h₁ hp)))⟩
  · rw [h₄.1, h₃.1, h₂.1, h₁.1]
  · rw [h₄.2.1, h₃.2.1, h₂.2.1, h₁.2.1]

/-- One more factor moved from `n!` into the accumulator. -/
theorem fact_step {acc n N : ℕ} (h : acc * n.factorial = N.factorial) (hn : n ≠ 0) :
    acc * n * (n - 1).factorial = N.factorial := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← h, Nat.factorial_succ, Nat.add_sub_cancel, mul_assoc]

/-- The obligation of `runFrom_triple`, for both bodies, under the rely that either may be
installed at any moment. `rg_vcgen` runs each body; what is left is that each round keeps the
invariant, wherever the environment acts. -/
theorem bodies_obey (p N : ℕ) : ∀ c ∈ Bodies p,
    (exec c : Comp C (Option ℕ)) ≤ Comp.spec fun res => rgt (Installs (Bodies p) p) Set.univ
      {x | ∀ k, x.1 ∈ Fact N k ∩ PointsInto (Bodies p) p → x.2 ∈ match res with
        | none => {s : Mach | s.acc = N.factorial}
        | some a => {_s | a = p} ∩ ⋃ n, ⋃ (_ : n < k), Fact N n ∩ PointsInto (Bodies p) p} := by
  rintro c (rfl | rfl) <;> rg_vcgen <;> intro s
  · -- One round, then a jump at a smaller bound.
    refine ⟨fun h0 k ⟨⟨_, hacc⟩, _⟩ => by simpa [h0] using hacc,
      fun h0 y h₁ y₁ h₂ y₂ h₃ y₃ h₄ k ⟨⟨hk, hacc⟩, hp⟩ => ?_⟩
    obtain ⟨hn, ha, hp⟩ := Installs.round hp h₁ h₂ h₃ h₄
    refine Set.mem_iUnion₂.mpr ⟨s.n, by omega, ⟨by omega, ?_⟩, hp⟩
    rw [ha, hn]
    exact fact_step hacc h0
  · -- Two rounds, each of which may halt.
    refine ⟨fun h0 k ⟨⟨_, hacc⟩, _⟩ => by simpa [h0] using hacc,
      fun h0 y h₁ y₁ h₂ y₂ h₃ y₃ h₄ => ⟨fun h0' k ⟨⟨_, hacc⟩, hp⟩ => ?_,
        fun h0' z h₁' z₁ h₂' z₂ h₃' z₃ h₄' k ⟨⟨hk, hacc⟩, hp⟩ => ?_⟩⟩
    · obtain ⟨hn, ha, -⟩ := Installs.round hp h₁ h₂ h₃ h₄
      have hacc' : y₃.acc * y₃.n.factorial = N.factorial := by
        rw [ha, hn]
        exact fact_step hacc h0
      simpa [h0'] using hacc'
    · obtain ⟨hn, ha, hp⟩ := Installs.round hp h₁ h₂ h₃ h₄
      have hacc' : y₃.acc * y₃.n.factorial = N.factorial := by
        rw [ha, hn]
        exact fact_step hacc h0
      obtain ⟨hn', ha', hp⟩ := Installs.round hp h₁' h₂' h₃' h₄'
      refine Set.mem_iUnion₂.mpr ⟨z₃.n + 1, by omega, ⟨rfl, ?_⟩, hp⟩
      rw [ha', hn']
      exact fact_step hacc' h0'

/-- **Landin's knot**: from `n = N` and `acc = 1`, the knot ends with `acc = N!`, while the
environment may install either body at `p` at any moment. -/
theorem knot_triple (p N : ℕ) :
    Comp.RGTriple (Installs (Bodies p) p) Set.univ {s | s.n = N ∧ s.acc = 1}
      (run (knot p) : Comp C Unit) fun _ => {s | s.acc = N.factorial} := by
  unfold run
  -- Tying the knot: the store, then the jump to `p`, where the invariant holds at `N + 1`.
  refine Comp.RGTriple.bind (q := fun res => match res with
    | none => ∅
    | some a => {_s | a = p} ∩ (Fact N (N + 1) ∩ PointsInto (Bodies p) p)) ?_ fun res => ?_
  · rg_vcgen
    rintro s ⟨rfl, hacc⟩ y h₁ y₁ h₂
    have hn : y₁.n = s.n := h₂.1.trans h₁.1
    have ha : y₁.acc = 1 := (h₂.2.1.trans h₁.2.1).trans hacc
    exact ⟨⟨by rw [hn], by rw [ha, hn, one_mul]⟩,
      Installs.pointsInto h₂ ⟨body p, .inl rfl, by simp⟩⟩
  · -- Then the rule for code pointers.
    cases res with
    | none => exact Comp.RGTriple.of_empty
    | some a =>
      by_cases ha : a = p
      · subst ha
        exact (runFrom_triple _ _ _ _ (bodies_obey a N)).conseq
          (fun s hs => Set.mem_iUnion.mpr ⟨N + 1, hs.2⟩) fun _ => subset_rfl
      · exact Comp.RGTriple.of_empty.conseq (fun s hs => (ha hs.1).elim) fun _ => subset_rfl

/-- Without interference, as a corollary: no environment is a stronger rely. -/
theorem knot_alone (p N : ℕ) :
    Comp.RGTriple (Set.diagonal Mach) Set.univ {s | s.n = N ∧ s.acc = 1}
      (run (knot p) : Comp C Unit) fun _ => {s | s.acc = N.factorial} :=
  (knot_triple p N).mono_rg (fun _ => Installs.of_diagonal) subset_rfl

/-! ### Beside a thread that swaps the code -/

/-- Install the unrolled body at `p`. -/
noncomputable def swap (p : ℕ) : Comp C Unit := store (cell p) (.code (body₂ p))

/-- Its one step installs a code of `Bodies p` and changes nothing else. -/
theorem swap_triple (p : ℕ) :
    Comp.RGTriple Set.univ (Installs (Bodies p) p) Set.univ (swap p : Comp C Unit)
      fun _ => Set.univ := by
  unfold swap
  rg_vcgen
  intro _ s
  exact ⟨rfl, rfl, fun a ha => by simp [Function.update_of_ne ha],
    .inr ⟨body₂ p, .inr rfl, by simp⟩⟩

variable [InfiniteSync C Mach]

/-- The knot and the swap in parallel: whenever the swap happens, before the knot is tied or
between any two of its steps, the knot ends with `N!`. By the rely-guarantee rule: the swap
guarantees what the knot relies on. -/
theorem knot_beside_swap (p N : ℕ) :
    Comp.RGTriple (Set.diagonal Mach) Set.univ {s | s.n = N ∧ s.acc = 1}
      (Comp.par (run (knot p)) (swap p) : Comp C (Unit × Unit))
      fun _ => {s | s.acc = N.factorial} := by
  refine Comp.RGTriple.conseq ?_ ?_ (Comp.RGTriple.par (knot_triple p N) (swap_triple p)
    (Set.union_subset (fun _ => Installs.of_diagonal) subset_rfl) (Set.subset_univ _)
    (Set.subset_univ _))
  · exact fun s hs => ⟨hs, trivial⟩
  · exact fun _ s hs => hs.1

end Showcase.CodePointers
