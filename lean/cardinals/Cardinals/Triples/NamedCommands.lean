module

public import Cardinals.Triples.NamedSweep

/-!
# Local arithmetic tests for successive bound commands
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
namespace Named

variable {s P E G J I L M : V} {A : Trial V}

namespace Tokens
variable {R : V → V → Prop} {C : Condition V m s} {F₀ : Page V}

theorem uses_def (args : Args V s n) (D : V) : ℒₒᵣ-relation (args.uses D) := by
  unfold Args.uses
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₂.comp (F := item) <;> infer_instance
  apply DefinableFunction₂.comp (F := zget)
  · infer_instance
  apply DefinableFunction₂.comp (F := zget) <;> infer_instance

theorem answer_def (Q : Ask V s n r) (A : Trial V) (D b : V) (yes : Bool) :
    ℒₒᵣ-relation₃[V] (fun T q z => Q.Answer A D b T q z yes) := by
  cases yes with
  | false =>
    have := (Q.check A D b).command.defined
    change ℒₒᵣ-relation₃[V] (fun T q _ => (Q.check A D b).command.holds T q)
    apply DefinableRel.comp (P := (Q.check A D b).command.holds) <;> infer_instance
  | true =>
    have := (Q.test A D b).defined
    have := usable_def A
    change ℒₒᵣ-relation₃[V] (fun T q z => usable A T z ∧ (Q.test A D b).holds T ⟪q,z⟫)
    apply Definable.and
    · apply DefinableRel.comp (P := usable A) <;> infer_instance
    apply DefinableRel.comp (P := (Q.test A D b).holds)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance

/-- The trial-dependent test family may be external. After fixing the
trial, only the arithmetic graph of a single rank test is needed. -/
theorem add_local (test : Local C) (Q : Ask V s n r) (yes : Bool) : Local (Q.add C yes) := by
  intro M D b P
  have := test M D b P
  have := ready_def M D
  have := uses_def Q.args D
  have := answer_def Q M D b yes
  change ℒₒᵣ-relation₃[V] (fun T E I =>
    C.holds M D b ⟨T,P,E,I⟩ ∧ r < M.h ∧ ∃ q, readyAt M D T n q ∧
      Q.args.uses D I q ∧ Q.Answer M D b T q (zget I s) yes)
  apply Definable.and
  · apply DefinableRel₃.comp (P := fun T E I => C.holds M D b ⟨T,P,E,I⟩) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel₃.comp (P := readyAt M D) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Q.args.uses D) <;> infer_instance
  apply DefinableRel₃.comp (P := fun T q z => Q.Answer M D b T q z yes)
  · infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := zget) <;> infer_instance


end Tokens
end Named
end TrialOrder
end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
