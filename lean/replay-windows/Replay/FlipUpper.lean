module
public import Replay.WitnessTowers
public import Replay.FullMeasure

@[expose] public section

/-! Standard arithmetic from a single tower operation. Unlike the
older representation interface, no assumption concerns Borel sets,
projective classes, trees, strategies or a base representation.
The cost is one extra Woodin at a fixed positive depth. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W
open Hom Host Arith

variable {D : Type} {R : D → D → Prop} {a b : D} {n : ℕ} {P : Predicate}

/-- External Martin–Steel input, specialized to countably many public
histories. For each lower completeness bound, remove the Baire index
while reversing simultaneous liftability. -/
def FlipAt (R : D → D → Prop) (b : D) : Prop :=
  ∀ (Y : Type) [Nonempty Y] (T : WeakTower (Points R b) Y),
    ∀ a, R a b → StrongAt (Points R a) (fun x y z => ¬T.accept x y z)

theorem flip_projection (f : FlipAt R b) (ab : R a b)
    (w : WeakAt (Points R b) (Hom.Code.project P)) :
    StrongAt (Points R a) (coProj P) := by
  obtain ⟨Y,hy,T,e⟩ := w
  let _ : Nonempty Y := hy
  change StrongAt _ (fun x y z => ¬ Hom.Code.project P x y z)
  rw [e]
  exact f Y T a ab

/-- All levels have the same invariant, including level zero. The
top measure handles a closed search for an analytic projection. -/
theorem Stack.weak_projection (s : Stack R n b) (M : FullRank R)
    (ms : ∀ d, Woodin R d → FlipAt R d) (h : PiLevel n P) :
    ∀ a, R a b → WeakAt (Points R a) (Hom.Code.project P) := by
  induction s generalizing P with
  | top m =>
    intro a ha
    cases h with
    | base hB =>
      obtain ⟨u⟩ := m.seed M ha
      exact u.analytic a (Hom.Code.projection (Hom.Code.both hB).1)
  | add wd lt _ ih =>
    intro a ha
    cases h with
    | step g => exact (flip_projection (ms _ wd) ha (ih g _ lt)).projected

theorem Stack.strong (s : Stack R (n+1) b) (M : FullRank R)
    (ms : ∀ d, Woodin R d → FlipAt R d) (h : PiLevel (n+1) P) :
    ∀ a, R a b → StrongAt (Points R a) P := by
  intro a ha
  cases s with
  | add wd lt t =>
    cases h with
    | step g => exact flip_projection (ms _ wd) ha (t.weak_projection M ms g _ lt)

theorem Stack.flip_trees (s : Stack R (n+1) b) (M : FullRank R)
    (ms : ∀ d, Woodin R d → FlipAt R d) : TreesAt (n+1) := by
  intro P h
  obtain ⟨a,ha⟩ := s.inhabited
  exact (s.strong M ms h a ha).tree

theorem Stack.flip_fixed (s : Stack R (n+1) b) (M : FullRank R)
    (ms : ∀ d, Woodin R d → FlipAt R d) : Qd (n+1) ∧ RWd (n+1) :=
  fixed_of_trees (s.flip_trees M ms)

/-- A different full rank can be used for each standard depth. -/
def AmbientFlip : Prop :=
  ∀ (D : Type) (R : D → D → Prop), FullRank R → ∀ d, Woodin R d → FlipAt R d

theorem flip_upper (ms : AmbientFlip) (h : FiniteRanks) :
    Q ∧ RW ∧ ∀ ρ, Fm.raw standard standardBinary.key ρ PA.feedback := by
  have trees (i : ℕ) : TreesAt (i+1) := by
    obtain ⟨E,S,M,d,c⟩ := h (i+1)
    obtain ⟨o,_,od⟩ := c.first.2.2.1
    obtain ⟨_,_,s⟩ := c.cap M.axioms o od
    exact s.flip_trees M (ms E S M)
  obtain ⟨q,r⟩ := diagonal_of_trees trees
  exact ⟨q,r,fun ρ => (PA.feedback_standard ρ).mpr r⟩

/-- A single full well-founded model with an internal ω-sequence.
This conclusion is about standard assignments. -/
theorem omega_flip_upper [Nonempty D] (M : FullRank R) (h : Models R omegaAxioms)
    (ms : ∀ d, Woodin R d → FlipAt R d) :
    Q ∧ RW ∧ ∀ ρ, Fm.raw standard standardBinary.key ρ PA.feedback := by
  have trees (i : ℕ) : TreesAt (i+1) := by
    obtain ⟨_,s⟩ := sequence_stacks h (i+1)
    exact s.flip_trees M ms
  obtain ⟨q,r⟩ := diagonal_of_trees trees
  exact ⟨q,r,fun ρ => (PA.feedback_standard ρ).mpr r⟩

end Replay.Refutation.Hilbert.W
