import RGAlgebra
import SepRG.CommandTactics

/-!
# 2. Rely-guarantee algebra, encoded in Lean

Rely-guarantee reasoning, recast as an algebra of commands, following Hayes and colleagues
(generalised rely-guarantee concurrency; the synchronous program algebra), whose Isabelle
development this follows closely. Programs **and** specifications are elements of one lattice
of commands `C`, and "`c` meets `d`" is just `c ≤ d`. Proof rules become algebraic laws, and
laws proved from the axioms hold in every model (S3 gives one).

The algebra is built in layers, and each layer supports its own logic:

1. a **complete lattice** of commands: arbitrary (not only finite) nondeterministic choice;
2. with **sequential composition and tests** (`SeqAlgebra`, `SeqTests`): `c ⨾ d` runs `c` then
   `d`, and the test `τ p` goes on where `p` holds; Hoare logic, with triples `{p} c {q}` defined
   as `τ p ⨾ c ≤ c ⨾ τ q`, as in Kleene algebra with tests;
3. with **parallel composition and weak conjunction** (`RelyGuaranteeAlgebra`), related by
   exchange laws;
4. with **program and environment steps** (`π r` and `ε r`; `Steps` supplies `π` alone, and
   `SyncSteps` adds `ε`): rely-guarantee specifications, which are themselves commands.

The order is the dual of the one in Hayes's papers, as in the Isabelle development, so that
composition distributes over joins (as in the quantales of separation logic): `c ≤ d` means `c`
refines `d`, `⊔` is nondeterministic choice, `⊤` is abort and `⊥` is magic (infeasible).

Each law below is an `example`, checked against the library. The last section works inside
refinements with the tactics S1 uses inside entailments, which are lattice-theoretic and so apply
here unchanged.
-/

namespace Showcase.Algebra

open RGAlgebra SeqAlgebra SeqTests RelyGuaranteeAlgebra Steps SyncSteps
open scoped SetRel

/-! ## 1. A complete lattice of commands

Commands form a complete lattice, and a completely distributive one: `⨆ i, c i` is nondeterministic
choice among *any* family, finite or not, and `⨅` exists too. `⊤` (abort) is refined by everything;
`⊥` (magic, no behaviours) refines everything. -/

section Lattice

variable {C : Type*} [SeqAlgebra C] (c d : C)

/-- Each alternative refines the choice, among infinitely many. -/
example (f : ℕ → C) : f 3 ≤ ⨆ n, f n := le_iSup f 3

example : c ≤ ⊤ := le_top

/-! ## 2. Sequential composition and tests: Hoare logic

`c ⨾ d` runs `c` then `d`, with unit `nil`; it distributes over every choice on the left and
every nonempty choice on the right. -/

example (S : Set C) : sSup S ⨾ d = ⨆ c ∈ S, c ⨾ d := sSup_seq S d
example : nil ⨾ c = c := nil_seq c

/-! Iteration `iter c` is the greatest fixed point of `x ↦ nil ⊔ c ⨾ x`: finitely or infinitely
many iterations. `fiter c`, the least, is the finite iterations. -/

example : iter c = nil ⊔ c ⨾ iter c := iter_unfold c
/-- Isolation: the finite iterations, or the infinite ones (`infiter`). -/
example : iter c = fiter c ⊔ infiter c := iter_isolation c

end Lattice

/-! A test `τ p` terminates where `p` holds and is magic elsewhere; a program step `π r` moves
the state along `r`. The Hoare triple `{p} c {q}` is `τ p ⨾ c ≤ c ⨾ τ q`: run from `p`, `c`
behaves as `c` followed by checking `q`. Its rules are laws of the algebra. -/

section Hoare

variable {α : Type} {C : Type*} [SeqAlgebra C] [SeqTests C (Set α)] [Steps C α]
  {p q r b : Set α} {c d : C}

example : HTriple p c q ↔ (τ p : C) ⨾ c ≤ c ⨾ τ q := Iff.rfl

example (h₁ : HTriple p c q) (h₂ : HTriple q d r) : HTriple p (c ⨾ d) r := h₁.seq h₂

/-- A step meets every triple its relation justifies. -/
example {r : Set (α × α)} (h : ∀ x ∈ r, x.1 ∈ p → x.2 ∈ q) : HTriple p (π r : C) q :=
  htriple_step h

/-- Choice among any set of commands: each must meet the triple. -/
example {S : Set C} (h : ∀ c ∈ S, HTriple p c q) : HTriple p (sSup S) q := HTriple.choice h

omit [Steps C α] in
/-- Conditionals and loops are built from tests, choice and iteration, and their rules are
derived, not assumed. -/
theorem if_rule (h₁ : HTriple (p ⊓ b) c q) (h₂ : HTriple (p ⊓ bᶜ) d q) :
    HTriple p (τ b ⨾ c ⊔ τ bᶜ ⨾ d) q :=
  ((HTriple.test p b).seq h₁).sup ((HTriple.test p bᶜ).seq h₂)

omit [Steps C α] in
/-- `while b do c` is `fiter (τ b ⨾ c) ⨾ τ bᶜ`: finitely many rounds of the body where `b`
holds, then `b` fails. -/
theorem while_rule (h : HTriple (p ⊓ b) c p) :
    HTriple p (fiter (τ b ⨾ c) ⨾ τ bᶜ) (p ⊓ bᶜ) :=
  ((HTriple.test p b).seq h).fiter.seq (HTriple.test p bᶜ)

end Hoare

section Examples

variable {C : Type*} [SeqAlgebra C] [SeqTests C (Set ℕ)] [Steps C ℕ]

/-- Choosing any even number, from infinitely many assignments, ends in an even number. -/
example : HTriple Set.univ (⨆ k : ℕ, π (fnRel fun _ => 2 * k) : C) {n | n % 2 = 0} :=
  HTriple.choice (by
    rintro _ ⟨k, rfl⟩
    exact htriple_fn fun _ _ => Nat.mul_mod_right 2 k)

/-- Counting down to zero. -/
example : HTriple (Set.univ : Set ℕ)
    (fiter (τ {n | 0 < n} ⨾ π (fnRel (· - 1))) ⨾ τ {n | 0 < n}ᶜ : C) {n | n = 0} :=
  (while_rule (htriple_fn fun _ _ => trivial)).conseq le_rfl fun n hn => by
    simpa using hn.2

end Examples

/-! ## 3. Parallel composition and weak conjunction

`c ∥ d` is a commutative monoid with unit `skip`, abort-strict. `c ⋒ d` does what both do,
step by step, like `⊓`, except that an abort on either side survives: weak conjunction. It is a
commutative idempotent monoid with unit `chaos` (anything but abort), and it is how
specifications combine. The operators are related by three exchange laws. -/

section Concurrency

variable {C : Type*} [RelyGuaranteeAlgebra C] (c c' d d' : C)

example : c ∥ d = d ∥ c := par_comm c d
example : skip ∥ c = c := skip_par c
example : ⊤ ∥ c = ⊤ := abort_par c
example : c ⋒ c = c := conj_idem c
example : chaos ⋒ c = c := chaos_conj c
example : c ⋒ ⊤ = ⊤ := conj_abort c

example : (c ⋒ d) ∥ (c' ⋒ d') ≤ (c ∥ c') ⋒ (d ∥ d') := par_conj_exchange c c' d d'
example : (c ∥ d) ⨾ (c' ∥ d') ≤ (c ⨾ c') ∥ (d ⨾ d') := seq_par_exchange c c' d d'
example : (c ⋒ d) ⨾ (c' ⋒ d') ≤ (c ⨾ c') ⋒ (d ⨾ d') := seq_conj_exchange c c' d d'

end Concurrency

/-! ## 4. Program and environment steps: rely-guarantee

Every step of a run is taken by the program (`π r`) or by its environment (`ε r`);
`atom g r = π g ⊔ ε r` is one step of either kind. A Hoare triple says nothing about the
environment's steps, which can invalidate what the program established: this is what relies and
guarantees describe. In `∥`, a program step of one thread is an environment step of the other;
in `⋒`, both sides take the same step. -/

section RelyGuarantee

variable {α : Type} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]
  [InfiniteSync C α]

/-- `skip` lets the environment take any steps; `chaos` allows any steps at all. -/
example : (skip : C) = iter (ε Set.univ) := skip_eq
example : (chaos : C) = iter (atom Set.univ Set.univ) := chaos_eq_iter

/-- In parallel, a joint step is one thread's program step that the other's rely admits, or an
environment step both admit. -/
example (g₁ r₁ g₂ r₂ : Set (α × α)) :
    (atom g₁ r₁ : C) ∥ atom g₂ r₂ = atom ((g₁ ∩ r₂) ∪ (g₂ ∩ r₁)) (r₁ ∩ r₂) :=
  atom_par_atom g₁ r₁ g₂ r₂

/-- Two threads never take a program step at once. -/
example (r s : Set (α × α)) : (π r : C) ∥ π s = ⊥ := par_step_step r s

/-- In weak conjunction, both sides take the same step. -/
example (g₁ r₁ g₂ r₂ : Set (α × α)) :
    (atom g₁ r₁ : C) ⋒ atom g₂ r₂ = atom (g₁ ∩ g₂) (r₁ ∩ r₂) :=
  atom_conj_atom g₁ r₁ g₂ r₂

/-! `rgSpec r g`: the program's steps are in `g` while the environment's are in `r`; once the
environment breaks `r`, anything may happen. Its two halves are the guarantee `guar g` and the
rely `rely r`; with a postcondition (`tspec q`: terminate, the end related to the start by `q`)
they make the rely-guarantee specification `rgt r g q`: rely `r`, guarantee `g`, postcondition
`q`, as one command. It has no precondition: a precondition is a test in front,
`τ p ⨾ c ≤ rgt r g q`. -/

example (r g : Set (α × α)) : (rgSpec r g : C) = nil ⊔ atom g r ⨾ rgSpec r g ⊔ ε rᶜ ⨾ ⊤ :=
  rgSpec_unfold r g

example (r g q : Set (α × α)) : (rgt r g q : C) = guar g ⋒ rely r ⋒ tspec q := rfl

/-- Guarantees combine by intersection under `⋒`, and by union under `∥`. -/
example (g₁ g₂ : Set (α × α)) : (guar g₁ : C) ⋒ guar g₂ = guar (g₁ ∩ g₂) :=
  guar_conj_guar g₁ g₂

example (g₁ g₂ : Set (α × α)) : (guar g₁ : C) ∥ guar g₂ = guar (g₁ ∪ g₂) :=
  guar_par_guar_union g₁ g₂

/-- The rely-guarantee rule for parallel composition is a refinement between specifications:
each thread relies on what the other guarantees. -/
example (r g₁ g₂ q₁ q₂ : Set (α × α)) :
    (rgt (r ∪ g₂) g₁ q₁ : C) ∥ rgt (r ∪ g₁) g₂ q₂ ≤ rgt r (g₁ ∪ g₂) (q₁ ∩ q₂) :=
  rgt_par_rgt_le r g₁ g₂ q₁ q₂

/-! The sequential rules are laws too, and they are what `rg_vcgen` composes (S4, S5): one
specification after another relates by the composition `a ○ b` of their relations, a test in
front restricts where it starts, a weaker postcondition, a stronger rely or a weaker guarantee is
met by what meets the original, and a specification relates only states that rely and guarantee
steps connect, `relRTC (r ∪ g)` being the reflexive transitive closure (trading). -/

example (r g a b : Set (α × α)) : (rgt r g a : C) ⨾ rgt r g b ≤ rgt r g (a ○ b) :=
  rgt_seq r g a b

example (p : Set α) (r g q : Set (α × α)) :
    (τ p : C) ⨾ rgt r g q ≤ rgt r g {x | x ∈ q ∧ x.1 ∈ p} :=
  test_seq_rgt p r g q

example {r g a b : Set (α × α)} (h : a ⊆ b) : (rgt r g a : C) ≤ rgt r g b := rgt_mono h

example {r r' g g' q : Set (α × α)} (hr : r' ⊆ r) (hg : g ⊆ g') :
    (rgt r g q : C) ≤ rgt r' g' q :=
  rgt_mono_rg hr hg

example (r g q : Set (α × α)) : (rgt r g q : C) = rgt r g (relRTC (r ∪ g) ∩ q) :=
  rgt_trading r g q

/-- Closing under a rely distributes over sequential composition. -/
example (r : Set (α × α)) (c d : C) :
    rely r ⋒ ((rely r ⋒ c) ⨾ (rely r ⋒ d)) = rely r ⋒ (c ⨾ d) :=
  rely_conj_seq r c d

end RelyGuarantee

/-! ## 5. Working inside a refinement

The tactics S1 uses inside separation-logic entailments need only lattice structure: `ac_cancel`
a monotone, associative, commutative operator, `residuate` and `res_mp` a residual, names
(`x ∷ c`) and `grw_in` the order itself. Parallel composition and weak conjunction are such
operators, with units `skip` and `chaos`, and commands form a completely distributive lattice, so
a frame, in which Heyting implication `⇨` is the residual of `⊓`. So the same tactics work on
refinements between commands. (`SepRG.CommandTactics` registers `∥` and `⋒`.) Only `sep_pull`,
which distributes the separating conjunction over joins, is particular to separation logic. -/

section Tactics

variable {α : Type} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]

/-- Threads common to both sides cancel, in any order; the rest is left to show. -/
example (c d d' e : C) (h : d ≤ d') : c ∥ d ∥ e ≤ e ∥ c ∥ d' := by
  ac_cancel
  exact h

/-- Weakening a guarantee under a rely is cancellation: the rely and the command cancel, and
the guarantees are left. -/
example (r g g' : Set (α × α)) (c : C) (h : g ⊆ g') :
    rely r ⋒ guar g ⋒ c ≤ c ⋒ guar g' ⋒ (rely r : C) := by
  ac_cancel
  exact guar_mono h

/-- Modus ponens with named commands: `h`, the weakest command that refines `d` alongside `c`,
used with `x`, gives `d`, named `q`. -/
example (c d e : C) : c ⊓ e ⊓ (c ⇨ d) ≤ d ⊓ e := by
  name_factors x y h
  -- x ∷ c ⊓ y ∷ e ⊓ h ∷ (c ⇨ d) ≤ d ⊓ e
  res_mp h using [x] as q
  -- q ∷ d ⊓ y ∷ e ≤ d ⊓ e
  ac_cancel

/-- Replacing a part in place: a rely is antitone, so weakening `rely r` to `rely r'` inside a
sequential composition asks for `r' ⊆ r`. -/
example (r r' : Set (α × α)) (c d s : C) (h : r' ⊆ r)
    (k : (rely r' ⋒ c) ⨾ d ≤ s) : (rely r ⋒ c) ⨾ d ≤ s := by
  grw_in (rely r : C) => rely r'
  · exact k
  · exact rely_mono h

/-- Search: a choice among infinitely many threads, its witness found by unification. -/
example (c : C) (f : ℕ → C) : c ∥ f 2 ≤ ⨆ n, c ∥ f n := by sep_auto

/-- Search with the residual of `⊓`. -/
example (c d e : C) : c ⊓ e ⊓ (c ⇨ d) ≤ d ⊓ e := by sep_auto

end Tactics

end Showcase.Algebra
