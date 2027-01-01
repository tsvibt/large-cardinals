module

public import Cardinals.Triples.ConstructStrong
public import Cardinals.Triples.SecondInner

/-! Arithmetic soundness for the diagonal iteration with all internal clubs. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples
open Construct
set_option maxHeartbeats 3000000

def secondTheory : SetTheory := insert secondAssertion 𝗭𝗙𝗖

def secondPremise : SetTheorySentence := SecondReflection.assertion enumeration

theorem second_interpreted (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (ok : V↓[ℒₛₑₜ] ⊧ secondPremise) : (Inner V)↓[ℒₛₑₜ] ⊧* secondTheory := by
  have := inner_zfc V
  exact Semantics.ModelsSet.insert_iff.mpr ⟨(adequate V).toClosedList.models_second ok,this⟩

theorem second_satisfiable_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    Satisfiable secondTheory :=
  by
    obtain ⟨U,W,Q,_,_,_,_,_,_,_,_,_,j,i,w,D,a⟩ := ambient_pair_of_triples f
    exact satisfiable_intro (Inner W) (second_interpreted W
      (SecondReflection.consequence uniform_enumeration U W Q j i w D a))

/-- Expand the large cardinal conclusion in the inner model. -/
theorem second_model_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ∃ (M : Type) (_ : SetStructure M) (_ : Nonempty M) (_ : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖),
      ∀ a : M, IsOrdinal a → ∃ κ : M, a ∈ κ ∧ SecondThrough κ κ ∧
        (∀ i ∈ κ, ∃ y ∈ κ, i ∈ y ∧ SecondThrough y y) ∧
        ∀ C : M, Iteration.Club κ C → ∀ i ∈ κ, ∃ y ∈ C, i ∈ y ∧ SecondThrough y y := by
  obtain ⟨U,W,Q,_,_,_,_,_,_,_,_,_,j,i,w,D,a⟩ := ambient_pair_of_triples f
  have := inner_zfc W
  have p := SecondReflection.consequence uniform_enumeration U W Q j i w D a
  exact ⟨Inner W,inferInstance,inferInstance,this,
    secondAssertion_iff.mp ((adequate W).toClosedList.models_second p)⟩

end Cardinals.Triples
end
