module

public import Cardinals.Triples.ClauseStart

/-!
# Address arrays for all parameters of each prescribed formula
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

open Classical in
def address (s z : V) := if π₁ z = 0 then π₂ z else s+1+π₂ z

theorem address_def (s : V) : ℒₒᵣ-relation[V] (fun z a => a = address s z) := by
  have d : ℒₒᵣ-relation[V] (fun z a =>
      (π₁ z = 0 ∧ a = π₂ z) ∨ (¬π₁ z = 0 ∧ a = s+1+π₂ z)) := by
    apply Definable.or
    all_goals
      apply Definable.and
      · try apply Definable.not
        apply DefinableRel.comp (P := Eq)
        · apply DefinableFunction₁.comp (F := pi₁); infer_instance
        infer_instance
      apply DefinableRel.comp (P := Eq)
      · infer_instance
      try
        apply DefinableFunction₂.comp (F := (· + ·))
        · infer_instance
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
  refine d.of_iff ?_
  intro v
  simp only [address]
  split <;> simp_all

def Parameters (s D H i I : V) :=
  ∀ k < width D (depthOf H i), zget I k = address s (refAt H i k)

theorem parameters_exist (s D H i : V) : ∃ I, Parameters s D H i I := by
  have := refAt_def H
  have dg : ℒₒᵣ-relation[V] (fun k a => a = address s (refAt H i k)) := by
    have := address_def s
    apply DefinableRel.comp (P := fun z a => a = address s z)
    · apply DefinableFunction₂.comp (F := refAt H) <;> infer_instance
    infer_instance
  exact array_choice (n := width D (depthOf H i)) dg (fun _ _ => ⟨_,rfl⟩)

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
