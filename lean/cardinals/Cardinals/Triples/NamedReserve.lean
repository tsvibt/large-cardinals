module

public import Cardinals.Triples.NamedBook

/-!
# An internal reserve for repeated two-way decisions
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

/-- Before choosing any trial, budget one pair of decisions for each
request. The reserve at the end is prescribed, so we prepend entries. -/
def Reserves (k u B : V) :=
  zget B u = k ∧ ∀ i < u, zget B i = twiceCost (zget B (i+1)+1)

theorem reserves_def (k : V) : ℒₒᵣ-relation (Reserves k) := by
  have twice : ℒₒᵣ-function₁[V] twiceCost := by unfold twiceCost; definability
  unfold Reserves
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  apply DefinableFunction₁.comp (F := twiceCost)
  apply DefinableFunction₂.comp (F := (· + ·))
  · apply DefinableFunction₂.comp (F := zget)
    · infer_instance
    apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  infer_instance

theorem reserves (k : V) : ∀ u : V, ∃ B, Reserves k u B := by
  refine Descent.induction ?_ ?_ ?_
  · have := reserves_def k
    apply Definable.exs
    apply DefinableRel.comp (P := Reserves k) <;> infer_instance
  · obtain ⟨B,get⟩ := constant_array k 1
    exact ⟨B,get 0 _root_.zero_lt_one,by simp⟩
  rintro u ⟨B,last,step⟩
  obtain ⟨P,hd⟩ := constant_array (twiceCost (zget B 0+1)) 1
  obtain ⟨L,first,rest⟩ := append_letters P 1 B (u+1)
  have shift (i) (hi : i ≤ u) : zget L (i+1) = zget B i := by
    rw [add_comm i]
    exact rest i (lt_succ_iff_le.mpr hi)
  refine ⟨L,(shift u le_rfl).trans last,?_⟩
  intro i hi
  have le := lt_succ_iff_le.mp hi
  rcases zero_or_succ i with rfl | ⟨j,rfl⟩
  · rw [first _ _root_.zero_lt_one,hd 0 _root_.zero_lt_one,shift 0 zero_le]
  rw [shift _ (lt_iff_succ_le.mpr le).le,shift _ le,step j (lt_iff_succ_le.mpr le)]


end Tokens
end Named
end TrialOrder
end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
