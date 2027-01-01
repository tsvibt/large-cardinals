module

public import Cardinals.Triples.ConstructLower
public import Cardinals.Triples.SequenceStrongCatalogue

/-! Arithmetic soundness for the diagonal iteration with all internal clubs. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples
open Construct
set_option maxHeartbeats 3000000

def diagonalTheory : SetTheory := insert strongAssertion 𝗭𝗙𝗖

theorem diagonal_interpreted : Interpreted diagonalTheory := by
  intro V _ _ _ ok
  have := inner_zfc V
  exact Semantics.ModelsSet.insert_iff.mpr ⟨(adequate V).toClosedList.models_strong ok,this⟩

theorem diagonal_reflection_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ArithmeticReflection diagonalTheory :=
  diagonal_interpreted.reflects f

theorem diagonal_satisfiable_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    Satisfiable diagonalTheory :=
  diagonal_interpreted.satisfiable f

/-- Expand the large cardinal conclusion in the inner model. -/
theorem diagonal_model_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ∃ (M : Type) (_ : SetStructure M) (_ : Nonempty M) (_ : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖),
      ∀ a : M, IsOrdinal a → ∃ κ : M, a ∈ κ ∧ StrongThrough κ κ ∧
        (∀ i ∈ κ, ∃ y ∈ κ, i ∈ y ∧ StrongThrough y y) ∧
        ∀ C : M, Iteration.Club κ C → ∀ i ∈ κ, ∃ y ∈ C, i ∈ y ∧ StrongThrough y y := by
  obtain ⟨U,W,Q,_,_,_,_,_,_,_,_,_,j,i,w,D,a⟩ := ambient_pair_of_triples f
  have := inner_zfc W
  have p := SequenceReflection.consequence uniform_enumeration U W Q j i w D a
  exact ⟨Inner W,inferInstance,inferInstance,this,
    strongAssertion_iff.mp ((adequate W).toClosedList.models_strong p)⟩

end Cardinals.Triples
end
