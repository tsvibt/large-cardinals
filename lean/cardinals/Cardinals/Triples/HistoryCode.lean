module

public import Cardinals.Triples.PriorReuse

/-!
# The record specification with both stage endpoints variable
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

theorem stable_all (b : V) : ℒₒᵣ-relation₅ (Stable A b) := by
  have := result_all A b
  have d : ℒₒᵣ-relation₅[V] (fun c n T q a =>
      ∀ W Z, Chain A.t A.h (cost A.h+1) T W → Chain A.t A.h (cost A.h+1) W Z →
        resultPair A b T W ⟪c,n⟫ q a) := by
    iterate 2 apply Definable.all
    iterate 2
      apply Definable.imp
      · apply DefinableRel₄.comp (P := Chain A.t) <;> infer_instance
    apply DefinableRel₅.comp (P := resultPair A b)
    · infer_instance
    · infer_instance
    · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    · infer_instance
    infer_instance
  simp only [resultPair,pi₁_pair,pi₂_pair] at d
  exact d

def moveOld (D U T n q : V) :=
  (par A D n).extend (point A.t U 0) (point A.t T 0) q

theorem moveOld_def (D : V) : ℒₒᵣ-function₄ (moveOld A D) := by
  have := moved_def A.L
  change ℒₒᵣ-function₄[V] (fun U T n q =>
    moved A.L (width D n) ⟪0,0,coord A.t U 0,coord A.t T 0⟫ q)
  apply DefinableFunction₃.comp (F := moved A.L)
  · apply DefinableFunction₂.comp (F := width) <;> infer_instance
  · apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;>
      apply DefinableFunction₂.comp (F := coord A.t) <;> infer_instance
  infer_instance

def readyAt (D U n q : V) :=
  (par A D n).valid (point A.t U 0) q ∧ (qual A D n).holds U q

theorem ready_def (D : V) : ℒₒᵣ-relation₃ (readyAt A D) := by
  have := accepts_def A.L
  have := every_def A.E
  unfold readyAt
  apply Definable.and
  · apply DefinableRel₃.comp (P := Accepts A.L)
    · apply DefinableFunction₂.comp (F := width) <;> infer_instance
    · apply DefinableFunction₂.comp (F := coord A.t) <;> infer_instance
    infer_instance
  apply DefinableRel₃.comp (P := Every A.E)
  · apply DefinableFunction₂.comp (F := width) <;> infer_instance
  · infer_instance
  infer_instance

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
