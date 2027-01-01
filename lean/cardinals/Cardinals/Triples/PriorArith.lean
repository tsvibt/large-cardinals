module

public import Cardinals.Triples.PriorFlag

/-!
# The whole query specification is arithmetical at a fixed trial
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

/-- Pair the code and depth to let the installation and reading columns both vary. -/
def resultPair (b T W p q a : V) := RecordsBits A b (π₁ p) (π₂ p) T W q a

theorem result_all (b : V) : ℒₒᵣ-relation₅ (resultPair A b) := by
  have dl := A.L.defined
  have dk := A.K.defined
  have de := A.E.defined
  have dp := A.rows.pos.defined
  have dn := A.rows.neg.defined
  have du := A.rows.pos.K.defined
  have da := later_all A
  have fp := flag_all b 11
  have fn := flag_all b 12
  have dx := pass_all A
  unfold resultPair RecordsBits Job.Agrees
  apply Definable.and
  · apply DefinableRel.comp (P := A.L.valid)
    · apply DefinableFunction₂.comp (F := coord A.t) <;> infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := A.E.holds) <;> infer_instance
  apply Definable.and
  · apply Definable.not
    apply DefinableRel₃.comp (P := leq)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    infer_instance
  apply Definable.and
  · apply Definable.not
    apply DefinableRel₃.comp (P := leq)
    · infer_instance
    · apply DefinableFunction₁.comp (F := boundary); infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := A.L.valid)
    · apply DefinableFunction₂.comp (F := coord A.t) <;> infer_instance
    apply DefinableFunction₃.comp (F := passLabel A) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := A.E.holds)
    · infer_instance
    apply DefinableFunction₃.comp (F := passLabel A) <;> infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := A.K.valid)
    · apply DefinableFunction₂.comp (F := coord A.t) <;> infer_instance
    infer_instance
  apply Definable.imp
  · apply DefinableRel.comp (P := A.E.holds)
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply Definable.imp
  · apply DefinableRel.comp (P := A.E.holds)
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply Definable.imp
  · apply Definable.not
    apply DefinableRel₃.comp (P := Outside) <;> infer_instance
  apply Definable.and
  · apply Definable.imp
    · apply DefinableRel₅.comp (P := flag b 11)
      · infer_instance
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      · apply DefinableFunction₁.comp (F := pi₂); infer_instance
      · infer_instance
      infer_instance
    apply Definable.not
    apply DefinableRel.comp (P := A.rows.pos.K.holds)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply Definable.and
  · apply Definable.imp
    · apply DefinableRel₅.comp (P := flag b 12)
      · infer_instance
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      · apply DefinableFunction₁.comp (F := pi₂); infer_instance
      · infer_instance
      infer_instance
    apply Definable.not
    apply DefinableRel.comp (P := A.rows.pos.holds)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply Definable.and
  · apply Definable.imp
    · apply DefinableRel₅.comp (P := flag b 11)
      · infer_instance
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      · apply DefinableFunction₁.comp (F := pi₂); infer_instance
      · infer_instance
      infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := A.rows.pos.holds)
      · infer_instance
      apply DefinableFunction₄.comp (F := later A) <;> infer_instance
    apply Definable.not
    apply DefinableRel.comp (P := A.rows.neg.holds)
    · infer_instance
    apply DefinableFunction₄.comp (F := later A) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel₅.comp (P := flag b 12)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    · infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := A.rows.neg.holds)
    · infer_instance
    apply DefinableFunction₄.comp (F := later A) <;> infer_instance
  apply Definable.not
  apply DefinableRel.comp (P := A.rows.pos.holds)
  · infer_instance
  apply DefinableFunction₄.comp (F := later A) <;> infer_instance

theorem result_def (b T : V) : ℒₒᵣ-relation₅ (resultAt A b T) := by
  have := result_all A b
  have d : ℒₒᵣ-relation₅[V] (fun W c n q a => resultPair A b T W ⟪c,n⟫ q a) := by
    apply DefinableRel₅.comp (P := resultPair A b)
    · infer_instance
    · infer_instance
    · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    · infer_instance
    infer_instance
  simp only [resultPair,pi₁_pair,pi₂_pair] at d
  exact d

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
