module

public import Cardinals.Triples.RawStep

/-!
# Uniform formulas as the number of names varies
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

open Tokens

theorem legal_vary (N : V) : ℒₒᵣ-relation (Tokens.Legal N) := by
  have := sf_def (M := V) ℒₛₑₜ
  unfold Tokens.Legal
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

theorem sat_vary (N : V) : ℒₒᵣ-relation₃ (Tokens.sat N) := by
  have := legal_vary N
  have := Tokens.assignment_def (V := V)
  have := Tokens.accepts_def (V := V)
  unfold Tokens.sat
  apply Definable.and
  · apply DefinableRel.comp (P := Tokens.Legal N)
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel₄.comp (P := Tokens.assignment)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    · iterate 3 apply DefinableFunction₁.comp (F := pi₂)
      infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    infer_instance
  apply DefinableRel₅.comp (P := Tokens.accepts)
  · apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  · apply DefinableFunction₁.comp (F := pi₁)
    iterate 2 apply DefinableFunction₁.comp (F := pi₂)
    infer_instance
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · apply DefinableFunction₁.comp (F := pi₂); infer_instance
  infer_instance

theorem hits_vary (N : V) : ℒₒᵣ-relation₃ (hits N) := by
  have := sat_vary N
  unfold hits
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
  apply DefinableRel₃.comp (P := Tokens.sat N) <;> infer_instance

theorem complete_vary (N : V) : ℒₒᵣ-relation₃ (Complete N) := by
  have := legal_vary N
  have := sat_vary N
  unfold Complete
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := Tokens.Legal N) <;> infer_instance
  apply Definable.and
  · apply Definable.biconditional
    · apply DefinableRel₃.comp (P := Tokens.sat N)
      · infer_instance
      · infer_instance
      apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    apply DefinableRel₃.comp (P := Tokens.sat N)
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply Definable.biconditional
  · apply Definable.not
    apply DefinableRel₃.comp (P := Tokens.sat N)
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply DefinableRel₃.comp (P := Tokens.sat N)
  · infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := pair) <;> infer_instance

def asserts (N s v w : V) :=
  ∀ x, Tokens.Legal N s x →
    (Tokens.sat N s v ⟪x,0⟫ → Tokens.sat N s w ⟪x,0⟫) ∧
    (¬Tokens.sat N s v ⟪x,0⟫ → Tokens.sat N s w ⟪x,1⟫)

theorem asserts_vary (N : V) : ℒₒᵣ-relation₃ (asserts N) := by
  have := legal_vary N
  have := sat_vary N
  unfold asserts
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := Tokens.Legal N) <;> infer_instance
  apply Definable.and
  · apply Definable.imp
    · apply DefinableRel₃.comp (P := Tokens.sat N)
      · infer_instance
      · infer_instance
      apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    apply DefinableRel₃.comp (P := Tokens.sat N)
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply Definable.imp
  · apply Definable.not
    apply DefinableRel₃.comp (P := Tokens.sat N)
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply DefinableRel₃.comp (P := Tokens.sat N)
  · infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := pair) <;> infer_instance

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
