module

public import Cardinals.Triples.CapLocal
public import Cardinals.Triples.NamedLocal

/-!
# Definability of the paired condition, the guarded tuples and their common readings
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

namespace Window
variable {s C J I P Q E G R L O : V}

theorem paired_def : ℒₒᵣ-relation₃ (Paired A) := by
  have := sends_def A
  have := marks_def A
  have := transfer_label_def A
  have := A.L.defined
  suffices h : ℒₒᵣ-relation₃ (pairedCode A) from h.of_iff fun _ => (paired_iff A).symm
  unfold pairedCode
  apply Definable.and
  · apply DefinableRel.comp (P := Column A.t) <;> infer_instance
  iterate 6 apply Definable.exs
  apply Definable.and
  · apply DefinableRel₄.comp (P := Available A.t) <;> infer_instance
  iterate 3
    apply Definable.and
    · apply DefinableRel₃.comp (P := Edge A.t) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Allowed A.t (point A.t A.B A.H)) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := Fixes)
    · infer_instance
    · apply DefinableFunction₃.comp (F := code) <;> infer_instance
    apply DefinableFunction₂.comp (F := coord A.t) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₄.comp (P := sendsCode A) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := A.L.valid)
    · apply DefinableFunction₂.comp (F := coord A.t) <;> infer_instance
    infer_instance
  iterate 2
    apply Definable.and
    · apply DefinableRel₃.comp (P := Marks A) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₅.comp (F := transferLabel A) <;> infer_instance
  apply DefinableRel.comp (P := Eq)
  · infer_instance
  apply DefinableFunction₅.comp (F := transferLabel A) <;> infer_instance

theorem local_pair (hi : i < s) (hj : j < s) : Named.Tokens.Local (pairedNames m hi hj) := by
  intro M _ _ _
  have := paired_def M
  apply DefinableRel₃.comp (P := Paired M)
  · infer_instance
  all_goals apply DefinableFunction₂.comp (F := zget) <;> infer_instance

def guarded (D n T u a : V) := Small A T a D n u

theorem guarded_def (D n : V) : ℒₒᵣ-relation₃ (guarded A D n) := by
  have := ready_def A D
  have := mixed_def A
  suffices h : ℒₒᵣ-relation₃ (fun T u a => readyAt A D T n u ∧
      ∀ i < width D n, mixed A ⟪item u i,a⟫) from h.of_iff fun _ => and_assoc.symm
  apply Definable.and
  · apply DefinableRel₃.comp (P := readyAt A D) <;> infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply DefinablePred.comp (P := mixed A)
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₂.comp (F := item) <;> infer_instance
  infer_instance

end Window
end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
