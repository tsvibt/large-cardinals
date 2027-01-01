module

public import Cardinals.Triples.HistoryResolve

/-!
# The assertion that a prefix of the request list has been executed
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

variable {s C J I P Q E G R L Y' : V}

theorem done_def (D T x r d P : V) : ℒₒᵣ-relation (doneAt A D T x r d P) := by
  have := ready_def A D
  have := past_def A.h x
  have := depthOf_def P
  have := tupleOf_def (V := V)
  have := labelOf_def (V := V)
  have := issued_def P r
  have := resolve_def A T x d
  have := refAt_def P
  unfold doneAt linked
  apply Definable.and
  · apply DefinableRel₃.comp (P := readyAt A D)
    · apply DefinableFunction₁.comp (F := pastAt A.h x); infer_instance
    · apply DefinableFunction₁.comp (F := depthOf P); infer_instance
    apply DefinableFunction₂.comp (F := tupleOf) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₂.comp (F := labelOf) <;> infer_instance
    apply DefinableFunction₂.comp (F := issued P r)
    · infer_instance
    apply DefinableFunction₂.comp (F := tupleOf) <;> infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·))
    · infer_instance
    apply DefinableFunction₂.comp (F := width)
    · infer_instance
    apply DefinableFunction₁.comp (F := depthOf P); infer_instance
  apply DefinableRel₄.comp (P := resolve A T x d)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₂.comp (F := refAt P) <;> infer_instance
  apply DefinableFunction₂.comp (F := item)
  · apply DefinableFunction₂.comp (F := tupleOf) <;> infer_instance
  infer_instance

def Executed (D T x r d P k E : V) :=
  ∀ i < k, doneAt A D T x r d P E i

theorem executed_def (D T x r d P : V) : ℒₒᵣ-relation (Executed A D T x r d P) := by
  have := done_def A D T x r d P
  unfold Executed
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply DefinableRel.comp (P := doneAt A D T x r d P) <;> infer_instance

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
