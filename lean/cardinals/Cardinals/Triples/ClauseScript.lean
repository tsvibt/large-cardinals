module

public import Cardinals.Triples.ClauseModel

/-!
# Adding membership guards to any chosen entries of an internal script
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

def guardCode (g c : V) := mux g 0 c (qqAnd guard02 c)

theorem guardCode_def : ℒₒᵣ-function₂[V] guardCode := by
  have : ℒₒᵣ-function₂[V] qqAnd := FFL.FirstOrder.Defined.to_definable ⟨qqAnd_defined.df⟩
  unfold guardCode
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := qqAnd) <;> infer_instance

theorem guarded_script (script : Script s m H) (G : V)
    (pos : ∀ i < m, zget G i ≠ 0 → 0 < depthOf H i) :
    ∃ K, Script s m K ∧ ∀ i < m, formulaOf K i = guardCode (zget G i) (formulaOf H i) ∧
      depthOf K i = depthOf H i ∧ ∀ k, refAt K i k = refAt H i k := by
  have := guardCode_def (V := V)
  have := formulaOf_def H
  have dg : ℒₒᵣ-relation[V] (fun i a =>
      a = ⟪guardCode (zget G i) (formulaOf H i),π₂ (zget H i)⟫) := by
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₂.comp (F := guardCode)
      · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
      apply DefinableFunction₁.comp (F := formulaOf H); infer_instance
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  obtain ⟨K,get⟩ := array_choice (n := m) dg (fun _ _ => ⟨_,rfl⟩)
  have eq (i : V) (hi : i < m) : formulaOf K i = guardCode (zget G i) (formulaOf H i) ∧
      depthOf K i = depthOf H i ∧ ∀ k, refAt K i k = refAt H i k := by
    simp only [formulaOf,depthOf,refAt,get i hi,pi₁_pair,pi₂_pair,and_self,implies_true]
  refine ⟨K,?_,eq⟩
  intro i hi
  obtain ⟨code,dep,refs⟩ := eq i hi
  rw [code,dep]
  refine ⟨?_,fun k => (refs k).symm ▸ (script i hi).2 k⟩
  have sf := (script i hi).1
  by_cases zero : zget G i = 0
  · simpa [guardCode,mux,zero] using sf
  simp [guardCode,mux,zero,guard_form (pos i hi zero),sf]

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
