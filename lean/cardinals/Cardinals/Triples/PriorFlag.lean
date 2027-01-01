module

public import Cardinals.Triples.PriorSize

/-!
# Arithmetic addresses for direct bits and transported readings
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

def flag (b j T c n q z : V) := bit b j c n T q z

theorem flag_all (b j : V) : ℒₒᵣ-relation₅ (flag b j) := by
  have := append_def (V := V)
  unfold flag bit
  apply DefinableRel₃.comp (P := bitAt)
  · infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₂.comp (F := (· + ·))
    · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₁.comp (F := appendPair)
  apply DefinableFunction₂.comp (F := pair) <;> infer_instance

theorem flag_def (b j T : V) : ℒₒᵣ-relation₄ (flag b j T) := by
  have := flag_all b j
  apply DefinableRel₅.comp (P := flag b j) <;> infer_instance

theorem later_all : ℒₒᵣ-function₄ (later A) := by
  have dl := A.L.send_defined
  have dk := A.K.send_defined
  change ℒₒᵣ-function₄[V] (fun T W a z =>
    ⟪A.L.send 0 0 (coord A.t T 0) (coord A.t W 0) a,
      A.K.send 0 0 (coord A.t T 0) (coord A.t W 0) z⟫)
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₅.comp (F := A.L.send)
    · infer_instance
    · infer_instance
    · apply DefinableFunction₂.comp (F := coord A.t) <;> infer_instance
    · apply DefinableFunction₂.comp (F := coord A.t) <;> infer_instance
    infer_instance
  apply DefinableFunction₅.comp (F := A.K.send)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₂.comp (F := coord A.t) <;> infer_instance
  · apply DefinableFunction₂.comp (F := coord A.t) <;> infer_instance
  infer_instance

theorem later_def (T : V) : ℒₒᵣ-function₃ (later A T) := by
  have := later_all A
  apply DefinableFunction₄.comp (F := later A) <;> infer_instance

def passLabel (T W a : V) := A.L.extend (point A.t T 0) (point A.t W 0) a

theorem pass_all : ℒₒᵣ-function₃ (passLabel A) := by
  have := A.L.send_defined
  change ℒₒᵣ-function₃[V] (fun T W a => A.L.send 0 0 (coord A.t T 0) (coord A.t W 0) a)
  apply DefinableFunction₅.comp (F := A.L.send)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₂.comp (F := coord A.t) <;> infer_instance
  · apply DefinableFunction₂.comp (F := coord A.t) <;> infer_instance
  infer_instance

theorem pass_def (T : V) : ℒₒᵣ-function₂ (passLabel A T) := by
  have := pass_all A
  apply DefinableFunction₃.comp (F := passLabel A) <;> infer_instance

def resultAt (b T W c n q a : V) := RecordsBits A b c n T W q a

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
