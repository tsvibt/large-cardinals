module

public import Cardinals.Triples.PriorArith

/-!
# Index record specifications by internal codes and the original parameter tuple
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 3500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace Prior
open Records OnePair ArithmeticRecord SavedRecord Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax

variable {w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y : V}

namespace TrialOrder
variable (A : Trial V)

def shifted (D U T i : V) :=
  moved A.L (width D (π₁ (π₂ i))) ⟪0,0,coord A.t U 0,coord A.t T 0⟫ (π₂ (π₂ i))

theorem shifted_def (D U T : V) : ℒₒᵣ-function₁ (shifted A D U T) := by
  have := moved_def A.L
  unfold shifted
  apply DefinableFunction₃.comp (F := moved A.L)
  · apply DefinableFunction₂.comp (F := width)
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  · infer_instance
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

def entry (D b U T i a : V) :=
  Stable A b (π₁ i) (π₁ (π₂ i)) T (shifted A D U T i) a

theorem entry_def (D b U T : V) : ℒₒᵣ-relation (entry A D b U T) := by
  have := shifted_def A D U T
  have := result_def A b T
  unfold entry Stable
  iterate 2 apply Definable.all
  iterate 2
    apply Definable.imp
    · apply DefinableRel₄.comp (P := Chain A.t) <;> infer_instance
  apply DefinableRel₅.comp (P := resultAt A b T)
  · infer_instance
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  · apply DefinableFunction₁.comp (F := shifted A D U T); infer_instance
  infer_instance

theorem entry_iff (D b U T c n q a : V) :
    entry A D b U T ⟪c,n,q⟫ a ↔ Stable A b c n T
      ((par A D n).extend (point A.t U 0) (point A.t T 0) q) a := by
  simp only [entry,shifted,pi₁_pair,pi₂_pair]
  exact Iff.rfl

theorem tabulate_partial {P : V → V → Prop} (d : ℒₒᵣ-relation P) (k : V) :
    ∃ r, ∀ i < k, (∃ a, P i a) → P i (zget r i) := by
  have ar : ℒₒᵣ-relation[V] (fun i a => (∃ u, P i u) → P i a) := by
    apply Definable.imp
    · apply Definable.exs
      apply DefinableRel.comp (P := P) <;> infer_instance
    apply DefinableRel.comp (P := P) <;> infer_instance
  apply array_choice ar
  intro i _
  by_cases h : ∃ a, P i a
  · obtain ⟨a,ha⟩ := h
    exact ⟨a,fun _ => ha⟩
  exact ⟨0,fun yes => (h yes).elim⟩

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
