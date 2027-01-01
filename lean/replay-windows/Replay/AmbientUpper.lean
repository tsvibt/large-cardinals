module
public import Replay.WoodinUpper
public import Replay.WInternalUpper

@[expose] public section

/-! A separate ambient reading of the conditional upper bound. For
standard depth n+1, one can work in a *different* full rank for each
n. There is no need for a single full model of the whole omega theory.
This file does not prove an interpretation in arbitrary ZFC models. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W
open Hom Host Arith
variable {D : Type} {R : D → D → Prop} {n : ℕ} {b : D}

/-- An external list of n+1 strictly increasing Woodins. -/
inductive Chain (R : D → D → Prop) : ℕ → D → Prop
  | last {a : D} : Woodin R a → Chain R 0 a
  | next {n : ℕ} {a b : D} : Woodin R a → R a b → Chain R n b → Chain R (n+1) a

theorem Chain.first (h : Chain R n b) : Woodin R b := by
  cases h with
  | last w => exact w
  | next w _ _ => exact w

/-- Replace the last Woodin with a measurable above the preceding
one. The lower bound a matters in the recursive call. -/
theorem Chain.cap (h : Chain R n b) (Z : Sets.Axioms R) :
    ∀ a, R a b → ∃ c, R a c ∧ Stack R n c := by
  induction h with
  | last w =>
    intro a ha
    obtain ⟨c,ac,_,m⟩ := w.measurable_above Z ha
    exact ⟨c,ac,.top m⟩
  | next w lt _ ih =>
    intro a ha
    obtain ⟨c,bc,s⟩ := ih _ lt
    exact ⟨_,ha,.add w bc s⟩

/-- External closure under subsets is stated explicitly. The rank
comparison with the usual ambient large-cardinal hypotheses is separate. -/
structure FullRank (R : D → D → Prop) : Prop where
  axioms : Sets.Axioms R
  wellFounded : WellFounded R
  full : ∀ a, ∀ P : D → Prop, ∃ b, ∀ x, R x b ↔ R x a ∧ P x

def FiniteRanks : Prop :=
  ∀ n : ℕ, ∃ (D : Type) (R : D → D → Prop), FullRank R ∧ ∃ b, Chain R n b

/-- Requiring the external comparison only for full, well-founded
domains avoids treating measures in a countable model as measures on
all external subsets. -/
def AmbientRepresentations : Prop :=
  ∀ (D : Type) (R : D → D → Prop), FullRank R → RepresentationInputs R

theorem ambient_fixed (ms : AmbientRepresentations) (M : FullRank R)
    (h : Chain R n b) : Qd (n+1) ∧ RWd (n+1) := by
  obtain ⟨o,_,ob⟩ := h.first.2.2.1
  obtain ⟨_,_,s⟩ := h.cap M.axioms o ob
  exact s.fixed_upper (ms D R M)

/-- A conditional standard-arithmetic statement. The representation
theorems and passage to suitable rank domains remain explicit. -/
theorem ambient_upper (ms : AmbientRepresentations) (h : FiniteRanks) :
    Q ∧ RW ∧ ∀ ρ, Fm.raw standard standardBinary.key ρ PA.feedback := by
  have q : Q := by
    intro k hk
    cases k with
    | zero => exact (Nat.lt_irrefl 0 hk).elim
    | succ n =>
      obtain ⟨E,S,M,b,c⟩ := h n
      exact (ambient_fixed ms M c).1 (n+1) hk
  have r := RW_of_Q q
  exact ⟨q,r,fun ρ => (PA.feedback_standard ρ).mpr r⟩

end Replay.Refutation.Hilbert.W
