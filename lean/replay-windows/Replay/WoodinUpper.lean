module
public import Replay.HomSystem
public import Replay.WLower

@[expose] public section

/-! The two representation inputs and the depth count. The output is
about Lean naturals. The model supplying the cardinals and the universe
in which the systems are built must be distinguished. In particular
we do not infer external determinacy from an arbitrary countable model. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W
open Hom Host Arith

variable {D : Type} {R : D → D → Prop} {n : ℕ} {b : D}

/-- n increasing Woodins followed by a measurable, starting at b. -/
inductive Stack (R : D → D → Prop) : ℕ → D → Prop
  | top {b : D} : Measurable R b → Stack R 0 b
  | add {n : ℕ} {a b : D} : Woodin R a → R a b → Stack R n b → Stack R (n+1) a

theorem Stack.inhabited (s : Stack R n b) : ∃ a, R a b := by
  cases s with
  | top h =>
    obtain ⟨o,_,ob⟩ := h.2.1
    exact ⟨o,ob⟩
  | add h _ _ =>
    obtain ⟨o,_,ob⟩ := h.2.2.1
    exact ⟨o,ob⟩

/-- No assumption about standardness or fullness for this extraction.
The conclusion for *internal* initial segments is resources. -/
theorem sequence_stacks [Nonempty D] (h : Models R omegaAxioms) (n : ℕ) :
    ∃ b, Stack R n b := by
  have Z := ((omega_models R).mp h).1
  obtain ⟨o,f,ho,hf,step⟩ := omega_pair R h
  have go (r : ℕ) : ∀ i, R i o → ∀ a, App R f i a →
      ∃ b, R a b ∧ Stack R r b := by
    induction r with
    | zero =>
      intro i hi a ha
      obtain ⟨a',d,ha',_,ad,wd⟩ := step i hi
      have e := hf.1.unique ha ha'
      subst a'
      obtain ⟨k,ak,_,mk⟩ := wd.measurable_above Z ad
      exact ⟨k,ak,.top mk⟩
    | succ r ih =>
      intro i hi a ha
      obtain ⟨j,hj,ij⟩ := ho.1.2.2 i hi
      obtain ⟨x,hx,_⟩ := hf.1.2 _ hj
      obtain ⟨b,xb,s⟩ := ih j hj x hx
      exact ⟨x,hf.2.1 i j ij a ha x hx,.add (hf.2.2 j x hx) xb s⟩
  obtain ⟨i,hi⟩ : ∃ i, R i o := by
    by_contra! e
    exact ho.1.2.1 e
  obtain ⟨a,ha,_⟩ := hf.1.2 _ hi
  obtain ⟨b,_,s⟩ := go n i hi a ha
  exact ⟨b,s⟩

/-- The external results in the precise form used by the induction.
The second field combines projection to weak homogeneity and the
Woodin complementation theorem. Neither field mentions games, winning,
the RW predicate, or determinacy. Both quantify over ambient reals. -/
structure RepresentationInputs (R : D → D → Prop) : Prop where
  base : ∀ k, Measurable R k → ∀ P, BorelBase P → Below R k (coProj P)
  step : ∀ k, Woodin R k → ∀ P, HomAt R k P → Below R k (coProj P)

private theorem predecessor {P : Predicate} (h : PiLevel (n+1) P) :
    ∃ Q, PiLevel n Q ∧ P = coProj Q := by
  cases h with
  | step g => exact ⟨_,g,rfl⟩

theorem Stack.homogeneous (s : Stack R n b) (ms : RepresentationInputs R)
    {P : Predicate} (h : PiLevel (n+1) P) : Below R b P := by
  induction s generalizing P with
  | top m =>
    obtain ⟨Q,hQ,rfl⟩ := predecessor h
    cases hQ with
    | base hB => exact ms.base _ m _ hB
  | add w lt _ ih =>
    obtain ⟨Q,hQ,rfl⟩ := predecessor h
    exact ms.step _ w Q (ih hQ _ lt)

theorem Stack.trees (s : Stack R n b) (ms : RepresentationInputs R) :
    TreesAt (n+1) := by
  intro P hP
  obtain ⟨a,ha⟩ := s.inhabited
  exact represented R (s.homogeneous ms hP a ha)

theorem Stack.fixed_upper (s : Stack R n b) (ms : RepresentationInputs R) :
    Qd (n+1) ∧ RWd (n+1) :=
  fixed_of_trees (s.trees ms)

/-- R is fixed. The representation hypotheses are external hypotheses
*at R*, not consequences of Models R omegaAxioms established here. -/
theorem upper [Nonempty D] (h : Models R omegaAxioms) (ms : RepresentationInputs R) :
    Q ∧ RW ∧ ∀ ρ, Fm.raw standard standardBinary.key ρ PA.feedback := by
  have trees (n : ℕ) : TreesAt (n+1) := by
    obtain ⟨b,s⟩ := sequence_stacks h n
    exact s.trees ms
  obtain ⟨q,r⟩ := diagonal_of_trees trees
  exact ⟨q,r,fun ρ => (PA.feedback_standard ρ).mpr r⟩

end Replay.Refutation.Hilbert.W
