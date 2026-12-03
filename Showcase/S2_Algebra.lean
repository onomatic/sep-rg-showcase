import RGAlgebra

/-!
# 2. Rely-guarantee algebra, encoded in Lean

Rely-guarantee reasoning, recast as an algebra of commands, following Hayes and colleagues
(generalised rely-guarantee concurrency; the synchronous program algebra), whose Isabelle
development this follows closely. Programs **and** specifications are elements of one lattice
of commands `C`, and "`c` meets `d`" is just `c ≤ d`. Proof rules become algebraic laws, and
laws proved from the axioms hold in every model (section 3 gives one).

The class is `RGAlgebra.RelyGuaranteeAlgebra C`: a completely distributive lattice with
sequential composition `⨾`, parallel composition `∥` and weak conjunction `⋒`, related by
exchange laws. Steps and tests over a state type `α` come in through `Tests` and `SyncSteps`.

The order is the dual of the one in Hayes's papers, as in the Isabelle development, so that
composition distributes over joins (as in the quantales of separation logic): `c ≤ d` means `c` refines `d`, `⊔` is nondeterministic choice, `⊤` is
abort and `⊥` is magic (infeasible).

Each law below is an `example`, checked against the library.
-/

namespace Showcase.Algebra

open RGAlgebra SeqAlgebra RelyGuaranteeAlgebra Steps SyncSteps

section Pure

variable {C : Type*} [RelyGuaranteeAlgebra C] (c c' d d' : C)

/-! ## The lattice: refinement and choice

`c ⊔ d` behaves as either; each branch refines the choice. `⊤` (abort) is refined by
everything, and `⊥` (magic, no behaviours at all) refines everything. -/

example : c ≤ c ⊔ d := le_sup_left
example : c ≤ ⊤ := le_top

/-! ## Sequential composition

`c ⨾ d` runs `c` then `d`. It is associative with unit `nil` (terminate at once), distributes
over choice, and nothing can follow an abort. -/

example : (c ⨾ d) ⨾ c' = c ⨾ (d ⨾ c') := seq_assoc c d c'
example : nil ⨾ c = c := nil_seq c
example : c ⨾ (d ⊔ d') = c ⨾ d ⊔ c ⨾ d' := seq_sup_right c d d'
example : ⊤ ⨾ c = ⊤ := abort_seq c

/-! Iteration `iter c` is the greatest fixed point of `x ↦ nil ⊔ c ⨾ x`: any number of
iterations, finitely or infinitely many. It splits into the finite iterations (the least fixed
point, `fiter`) and the infinite ones, and is reasoned about by induction. -/

example : iter c = nil ⊔ c ⨾ iter c := iter_unfold c
example : iter c = fiter c ⊔ infiter c := iter_isolation c
example (x : C) (h : x ≤ d ⊔ c ⨾ x) : x ≤ iter c ⨾ d := iter_induct h

/-! ## Parallel composition

`c ∥ d` is a commutative monoid with unit `skip` (terminate, letting the environment act). It
distributes over nonempty choice, and is abort-strict: a thread that aborts aborts the whole. -/

example : c ∥ d = d ∥ c := par_comm c d
example : skip ∥ c = c := skip_par c
example : ⊤ ∥ c = ⊤ := abort_par c

/-! ## Weak conjunction

`c ⋒ d` does what both do, step by step, like `⊓`, except that if either aborts, so does the
conjunction: weak, because abort is not cancelled by the other side. It is a commutative
idempotent monoid with unit `chaos` (anything but abort). It is how specifications combine: a
specification is a weak conjunction of a guarantee, a rely and a postcondition. -/

example : c ⋒ c = c := conj_idem c
example : chaos ⋒ c = c := chaos_conj c
example : c ⋒ ⊤ = ⊤ := conj_abort c

/-! ## Exchange laws

The three operators interact only through interchange laws, one for each pair. -/

example : (c ⋒ d) ∥ (c' ⋒ d') ≤ (c ∥ c') ⋒ (d ∥ d') := par_conj_exchange c c' d d'
example : (c ∥ d) ⨾ (c' ∥ d') ≤ (c ⨾ c') ∥ (d ⨾ d') := seq_par_exchange c c' d d'
example : (c ⋒ d) ⨾ (c' ⋒ d') ≤ (c ⨾ c') ⋒ (d ⨾ d') := seq_conj_exchange c c' d d'

end Pure

/-! ## Steps and tests

Over states `α`: a test `τ p` terminates where `p` holds (and is magic elsewhere); a program
step `π r` and an environment step `ε r` each move the state along `r`. Every step of a run is
taken either by the program or by its environment. `atom g r = π g ⊔ ε r` is one step of either
kind. -/

section Steps

variable {α : Type} {C : Type*} [RelyGuaranteeAlgebra C] [Tests C (Set α)] [SyncSteps C α]
  [InfiniteSync C α]

/-- `skip` lets the environment take any steps; `chaos` allows any steps at all. -/
example : (skip : C) = iter (ε Set.univ) := skip_eq
example : (chaos : C) = iter (atom Set.univ Set.univ) := chaos_eq_iter

/-- In parallel, a program step of one thread is an environment step of the other. -/
example (g₁ r₁ g₂ r₂ : Set (α × α)) :
    (atom g₁ r₁ : C) ∥ atom g₂ r₂ = atom ((g₁ ∩ r₂) ∪ (g₂ ∩ r₁)) (r₁ ∩ r₂) :=
  atom_par_atom g₁ r₁ g₂ r₂

/-- Two threads never take a program step at once. -/
example (r s : Set (α × α)) : (π r : C) ∥ π s = ⊥ := par_step_step r s

/-- In weak conjunction, both sides take the same step. -/
example (g₁ r₁ g₂ r₂ : Set (α × α)) :
    (atom g₁ r₁ : C) ⋒ atom g₂ r₂ = atom (g₁ ∩ g₂) (r₁ ∩ r₂) :=
  atom_conj_atom g₁ r₁ g₂ r₂

/-! ## Rely-guarantee specifications, as commands

`rgSpec r g`: the program's steps are in `g` while the environment's are in `r`; once the
environment breaks `r`, anything may happen (abort). It is a greatest fixed point. The guarantee
and the rely are its two halves, and with a postcondition (`tspec q`: terminate, related to the
start by `q`) they make the usual rely-guarantee quintuple, as one command `rgt r g q`. -/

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

/-- Closing under a rely distributes over sequential composition. -/
example (r : Set (α × α)) (c d : C) :
    rely r ⋒ ((rely r ⋒ c) ⨾ (rely r ⋒ d)) = rely r ⋒ (c ⨾ d) :=
  rely_conj_seq r c d

end Steps

end Showcase.Algebra
