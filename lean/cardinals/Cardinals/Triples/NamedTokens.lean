module

public import Cardinals.Triples.NamedResult

/-!
# Uniform arithmetic tests of compiled signs across varying trials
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

/-- A request stores c, n and an array of addresses. Use zget's default
zero for the compiler's padding positions. A token pairs the request
with zero for positive, or any nonzero value for negative. -/
def Legal (N s x : V) :=
  π₁ x + π₁ (π₂ x) ≤ N ∧ IsSemiformula ℒₛₑₜ (π₁ (π₂ x)) (π₁ x) ∧
    ∀ i, zget (π₂ (π₂ x)) i < s

def assignment (D I x q : V) :=
  tailAt q (width D (π₁ (π₂ x))) = 0 ∧
  ∀ i < width D (π₁ (π₂ x)), item q i = zget I (zget (π₂ (π₂ x)) i)

def accepts (b T x z q : V) :=
  (z = 0 ∧ bitAt b 11 ⟪π₁ x,π₁ (π₂ x),T,q⟫) ∨
  (z ≠ 0 ∧ bitAt b 12 ⟪π₁ x,π₁ (π₂ x),T,q⟫)

def frame (D b T I : V) := ⟪D,b,T,I⟫

def sat (N s v p : V) :=
  Legal N s (π₁ p) ∧ ∃ q,
    assignment (π₁ v) (π₂ (π₂ (π₂ v))) (π₁ p) q ∧
    accepts (π₁ (π₂ v)) (π₁ (π₂ (π₂ v))) (π₁ p) (π₂ p) q

theorem legal_def (N s : V) : ℒₒᵣ-predicate (Legal N s) := by
  have := sf_def (M := V) ℒₛₑₜ
  unfold Legal
  apply Definable.and
  · apply DefinableRel.comp (P := (· ≤ ·))
    · apply DefinableFunction₂.comp (F := (· + ·))
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := IsSemiformula ℒₛₑₜ)
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply Definable.all
  apply DefinableRel.comp (P := (· < ·))
  · apply DefinableFunction₂.comp (F := zget)
    · iterate 2 apply DefinableFunction₁.comp (F := pi₂)
      infer_instance
    infer_instance
  infer_instance

theorem assignment_def : ℒₒᵣ-relation₄[V] assignment := by
  unfold assignment
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₂.comp (F := tailAt)
      · infer_instance
      apply DefinableFunction₂.comp (F := width)
      · infer_instance
      apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·))
    · infer_instance
    apply DefinableFunction₂.comp (F := width)
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₂.comp (F := item) <;> infer_instance
  apply DefinableFunction₂.comp (F := zget)
  · infer_instance
  apply DefinableFunction₂.comp (F := zget)
  · iterate 2 apply DefinableFunction₁.comp (F := pi₂)
    infer_instance
  infer_instance

theorem accepts_def : ℒₒᵣ-relation₅[V] accepts := by
  unfold accepts
  apply Definable.or
  all_goals
    apply Definable.and
    · definability
    apply DefinableRel₃.comp (P := bitAt)
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance

theorem sat_def (N s : V) : ℒₒᵣ-relation (sat N s) := by
  have := legal_def N s
  have := assignment_def (V := V)
  have := accepts_def (V := V)
  unfold sat
  apply Definable.and
  · apply DefinablePred.comp (P := Legal N s)
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel₄.comp (P := assignment)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    · iterate 3 apply DefinableFunction₁.comp (F := pi₂)
      infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    infer_instance
  apply DefinableRel₅.comp (P := accepts)
  · apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  · apply DefinableFunction₁.comp (F := pi₁)
    iterate 2 apply DefinableFunction₁.comp (F := pi₂)
    infer_instance
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · apply DefinableFunction₁.comp (F := pi₂); infer_instance
  infer_instance

theorem sat_frame (N s D b T I p : V) :
    sat N s (frame D b T I) p ↔ Legal N s (π₁ p) ∧ ∃ q,
      assignment D I (π₁ p) q ∧ accepts b T (π₁ p) (π₂ p) q := by
  simp only [sat,frame,pi₁_pair,pi₂_pair]

end Tokens

end Named
end TrialOrder
end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
