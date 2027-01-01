module

public import Cardinals.Triples.RowTrialFacts

/-!
# A fixed bounded test for the reflection target

Prenex normalization is applied once to the standard arithmetic
predicate for partial truth. Its matrix has two inputs, a witness
and an arbitrary sentence code. Only the inputs vary between trials.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Reflection SetTheory
open scoped FFL.FirstOrder.Bounding

namespace Verification

def matrix (φ : Reflection.Predicate) : ℬ[<, ℒₒᵣ].Semiformula Empty 2 :=
  φ.sigma_prop.prenex.matrix

def accepts (φ : Reflection.Predicate) (x y : M) : Prop :=
  BoundedSatisfied (matrixToVec ![y,x]) (⌜(matrix φ).val⌝ : M)

theorem accepts_iff (φ : Reflection.Predicate) (x y : M) :
    accepts φ x y ↔ M ⊧/![y,x] (matrix φ).val :=
  boundedSatisfied_quote_iff (matrix φ).bounded ![y,x]

theorem holds_iff (φ : Reflection.Predicate) (x : M) :
    Holds φ x ↔ ∃ y, accepts φ x y := by
  have e := models_iff_of_provable_iff (φ.sigma_prop.provable_prenex 𝗜𝚺₁) M ![x]
  refine e.trans ?_
  simp only [accepts_iff]
  rfl

end Verification

end Cardinals.Triples.Selection
end
