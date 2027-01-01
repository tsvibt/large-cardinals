module

public import Cardinals.Triples.HistoryTransfer

/-!
# The shifted formula requirement is arithmetical with all data variable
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

theorem sends_def : ℒₒᵣ-relation₄ (sendsAt A) := by
  unfold sendsAt
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
  apply DefinableRel₄.comp (P := ties false)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₄.comp (F := run)
    · infer_instance
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := coord A.t) <;> infer_instance
  apply DefinableFunction₂.comp (F := coord A.t) <;> infer_instance

theorem transfer_label_def : Language.DefinableFunction₅ ℒₒᵣ (transferLabel A) := by
  have := A.L.send_defined
  unfold transferLabel
  apply DefinableFunction₅.comp (F := A.L.send)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₂.comp (F := coord A.t) <;> infer_instance
  · apply DefinableFunction₂.comp (F := coord A.t) <;> infer_instance
  infer_instance

theorem renewable_def (D b : V) : ℒₒᵣ-relation₅ (Renewable A D b) := by
  have := stable_all A b
  have := sends_def A
  have := moved_def A.L
  have := transfer_label_def A
  unfold Renewable transferTuple
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₃.comp (P := Edge A.t) <;> infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := Column A.t) <;> infer_instance
  iterate 2 apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := Allowed A.t (point A.t A.B A.H)) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel₄.comp (P := sendsAt A) <;> infer_instance
  apply DefinableRel₅.comp (P := Stable A b)
  · infer_instance
  · infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := moved A.L)
    · apply DefinableFunction₂.comp (F := width) <;> infer_instance
    · apply DefinableFunction₂.comp (F := pair)
      · infer_instance
      apply DefinableFunction₂.comp (F := pair)
      · infer_instance
      apply DefinableFunction₂.comp (F := pair) <;>
        apply DefinableFunction₂.comp (F := coord A.t) <;> infer_instance
    infer_instance
  apply DefinableFunction₅.comp (F := transferLabel A) <;> infer_instance

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
