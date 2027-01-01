module

public import Cardinals.Triples.SepSlots

/-!
# Exact connective and binder laws with a single code budget
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

namespace Profile.Matrix



variable {Q G : (V → V → Prop) → V → Prop}

theorem Reads.conj (l : Reads n u Q) (r : Reads n v G) :
    Reads n (qqAnd u v) (fun E I => Q E I ∧ G E I) := by
  refine ⟨IsSemiformula.and.mpr ⟨l.1,r.1⟩,fun M P sat h I => ?_⟩
  exact (sat.booleans.conj _ _ _ _ h l.1 r.1).trans
    (and_congr (l.2 M P sat (subBudget h (by simp)) I)
      (r.2 M P sat (subBudget h (by simp)) I))

theorem Reads.disj (l : Reads n u Q) (r : Reads n v G) :
    Reads n (qqOr u v) (fun E I => Q E I ∨ G E I) := by
  refine ⟨IsSemiformula.or.mpr ⟨l.1,r.1⟩,fun M P sat h I => ?_⟩
  exact (sat.booleans.disj _ _ _ _ h l.1 r.1).trans
    (or_congr (l.2 M P sat (subBudget h (by simp)) I)
      (r.2 M P sat (subBudget h (by simp)) I))

theorem Reads.both (l : Reads n u Q) (r : Reads n v G) :
    Reads n (equivCode u v) (fun E I => (Q E I ↔ G E I)) := by
  refine ⟨equiv_form l.1 r.1,fun M P sat h I => ?_⟩
  have left : qqOr (neg ℒₛₑₜ v) u+n ≤ M := subBudget h (by simp [equivCode])
  have right : qqOr (neg ℒₛₑₜ u) v+n ≤ M := subBudget h (by simp [equivCode])
  exact (sat.equiv l.1 r.1 h I).trans
    (iff_congr (l.2 M P sat (subBudget left (by simp)) I)
      (r.2 M P sat (subBudget right (by simp)) I))

/-- Keeping u as a subformula makes the same budget cover both signs. -/
def deny (u : V) := equivCode u qqFalsum

theorem Reads.negative (l : Reads n u Q) :
    Reads n (deny u) (fun E I => ¬Q E I) := by
  have r : Reads n qqFalsum (fun _ _ => False) :=
    ⟨by simp,fun _ _ sat bd I => iff_false_intro (sat.booleans.bot _ I bd)⟩
  simpa only [deny,iff_false] using l.both r

theorem Reads.univ (l : Reads (n+1) u Q) :
    Reads n (qqAll u) (fun E I => ∀ x, Q E (prepend x I)) := by
  refine ⟨by simpa using l.1,fun M P sat h I => ?_⟩
  exact (sat.quantifiers.all _ _ _ h l.1).trans
    (forall_congr' fun x => l.2 M P sat (bindBudget h (by simp)) _)

theorem Reads.someVar (l : Reads (n+1) u Q) :
    Reads n (qqExs u) (fun E I => ∃ x, Q E (prepend x I)) := by
  refine ⟨by simpa using l.1,fun M P sat h I => ?_⟩
  exact (sat.quantifiers.exs _ _ _ h l.1).trans
    (exists_congr fun x => l.2 M P sat (bindBudget h (by simp)) _)

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
