module

public import Cardinals.Triples.CapDefined

/-!
# Arithmetic progress for successive decisions on one tuple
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

def yesAt (b n i c T u a : V) := bitAt b i ⟪c,n+1,T,u,a⟫

theorem yesAt_def (b n i : V) : ℒₒᵣ-relation₄ (yesAt b n i) := by
  unfold yesAt
  apply DefinableRel₃.comp (P := bitAt)
  · infer_instance
  · infer_instance
  iterate 3
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
  apply DefinableFunction₂.comp (F := pair) <;> infer_instance

def through (N b n i T u a d : V) :=
  ∀ c < i, c+(n+1) ≤ N → IsSemiformula ℒₛₑₜ (n+1) c →
    (yesAt b n 11 c T u a ∧ yesAt b n 11 c T u d) ∨
    (yesAt b n 12 c T u a ∧ yesAt b n 12 c T u d)

theorem through_def (N b n : V) : ℒₒᵣ-relation₅ (through N b n) := by
  have := sf_def (M := V) ℒₛₑₜ
  have := yesAt_def b n 11
  have := yesAt_def b n 12
  unfold through
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ≤ ·))
    · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    infer_instance
  apply Definable.imp
  · apply DefinableRel.comp (P := IsSemiformula ℒₛₑₜ) <;> infer_instance
  apply Definable.or
  · apply Definable.and <;> apply DefinableRel₄.comp (P := yesAt b n 11) <;> infer_instance
  apply Definable.and <;> apply DefinableRel₄.comp (P := yesAt b n 12) <;> infer_instance

def extra (h _i k : V) := State.reserve (h+k)

theorem extra_def (h : V) : ℒₒᵣ-function₂ (extra h) := by
  unfold extra State.reserve Named.twiceCost
  definability

def remaining (h k : V) := Selection.run (extra h) k

theorem remaining_def (h k : V) : ℒₒᵣ-function₁ (remaining h k) :=
  Selection.run_def (extra_def h) k

theorem next_budget (h k : V) (hi : i+1 ≤ N) :
    remaining h k (N-i) = State.reserve (h+remaining h k (N-(i+1))) := by
  have eq : N-i = N-(i+1)+1 := by
    obtain ⟨j,rfl⟩ := le_iff_exists_add.mp hi
    rw [add_tsub_cancel_left,add_assoc,add_tsub_cancel_left,add_comm]
  rw [eq]
  exact Selection.run_succ (extra_def h) k _

variable (P₀ : V → V → V → V → Prop)

def progress (N D b n k i : V) :=
  ∃ T u a d W, Paired A T a d ∧ guarded A D n T u a ∧ P₀ T u a d ∧
    through N b n i T u a d ∧ Chain A.t A.h (remaining A.h k (N-i)) T W

theorem progress_def (ar : ℒₒᵣ-relation₄ P₀) (N D b n k : V) :
    ℒₒᵣ-predicate (progress A P₀ N D b n k) := by
  have := through_def N b n
  have := paired_def A
  have := guarded_def A D n
  have := remaining_def A.h k
  unfold progress
  iterate 5 apply Definable.exs
  apply Definable.and
  · apply DefinableRel₃.comp (P := Paired A) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := guarded A D n) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₄.comp (P := P₀) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₅.comp (P := through N b n) <;> infer_instance
  apply DefinableRel₄.comp (P := Chain A.t)
  · infer_instance
  · apply DefinableFunction₁.comp (F := remaining A.h k)
    apply DefinableFunction₂.comp (F := (· - ·)) <;> infer_instance
  · infer_instance
  infer_instance

end Window
end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
