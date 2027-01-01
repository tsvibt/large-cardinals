module

public import Cardinals.Triples.HistoryTransport

/-!
# Internal lists of formulas with references to earlier outputs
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

/-- Each entry of P consists of a formula code, a depth and an array of
references. Each entry of E consists of a realized tuple and a label. -/
def formulaOf (P i : V) := π₁ (zget P i)
def depthOf (P i : V) := π₁ (π₂ (zget P i))
def refAt (P i j : V) := zget (π₂ (π₂ (zget P i))) j
def tupleOf (E i : V) := π₁ (zget E i)
def labelOf (E i : V) := π₂ (zget E i)

def validRef (s i z : V) :=
  (π₁ z = 0 ∧ π₂ z ≤ s) ∨ (π₁ z ≠ 0 ∧ π₂ z < i)

def RequestsAt (N s m D P : V) :=
  ∀ i < m, allowedCode N (formulaOf P i) (depthOf P i) ∧
    ∀ j < width D (depthOf P i), validRef s i (refAt P i j)

theorem formulaOf_def (P : V) : ℒₒᵣ-function₁ (formulaOf P) := by
  unfold formulaOf
  apply DefinableFunction₁.comp (F := pi₁)
  apply DefinableFunction₂.comp (F := zget) <;> infer_instance

theorem depthOf_def (P : V) : ℒₒᵣ-function₁ (depthOf P) := by
  unfold depthOf
  apply DefinableFunction₁.comp (F := pi₁)
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₂.comp (F := zget) <;> infer_instance

theorem refAt_def (P : V) : ℒₒᵣ-function₂ (refAt P) := by
  unfold refAt
  apply DefinableFunction₂.comp (F := zget)
  · apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  infer_instance

theorem tupleOf_def : ℒₒᵣ-function₂[V] tupleOf := by
  unfold tupleOf
  apply DefinableFunction₁.comp (F := pi₁)
  apply DefinableFunction₂.comp (F := zget) <;> infer_instance

theorem labelOf_def : ℒₒᵣ-function₂[V] labelOf := by
  unfold labelOf
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₂.comp (F := zget) <;> infer_instance

def issued (P r i q : V) :=
  zget (zget r i) ⟪formulaOf P i,depthOf P i,q⟫

theorem issued_def (P r : V) : ℒₒᵣ-function₂ (issued P r) := by
  have := formulaOf_def P
  have := depthOf_def P
  unfold issued
  apply DefinableFunction₂.comp (F := zget)
  · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₁.comp (F := formulaOf P); infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₁.comp (F := depthOf P); infer_instance
  infer_instance

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
