module

public import Cardinals.Triples.RawRead

/-!
# Arithmetic quantification over every allowed future image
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

def permitted (o k f : V) :=
  ((ValidWord (carrier (worldOf o)) f k) ∧ (∀ x, ((x ∈ (carrier (worldOf o))) → ((leq (worldOf o) x
    (GroundCode.entry o (start o) (ht o))) → (level (worldOf o) (Internal.run k (graph (worldOf o)) f x)
    x)))))

instance permitted_def : ℒₒᵣ-relation₃[V] permitted := by
  unfold permitted
  apply Definable.and
  · apply DefinableRel₃.comp (P := ValidWord)
    · apply DefinableFunction₁.comp (F := carrier)
      apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · infer_instance
    infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := carrier)
    apply DefinableFunction₁.comp (F := worldOf); infer_instance
  apply Definable.imp
  · apply DefinableRel₃.comp (P := leq)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · infer_instance
    apply DefinableFunction₃.comp (F := GroundCode.entry)
    · infer_instance
    · apply DefinableFunction₁.comp (F := start); infer_instance
    apply DefinableFunction₁.comp (F := ht); infer_instance
  apply DefinableRel₃.comp (P := level)
  · apply DefinableFunction₁.comp (F := worldOf); infer_instance
  · apply DefinableFunction₄.comp (F := Internal.run)
    · infer_instance
    · apply DefinableFunction₁.comp (F := graph)
      apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · infer_instance
    infer_instance
  infer_instance

def lands (o k f T W : V) :=
  ((∀ i, ((i < (ht o)) → (level (worldOf o) (Internal.run k (graph (worldOf o)) f (GroundCode.entry o T
    i)) (GroundCode.entry o W i)))) ∧ (leq (worldOf o) (Internal.run k (graph (worldOf o)) f
    (GroundCode.entry o T (ht o))) (GroundCode.entry o W (ht o))))

instance lands_def : ℒₒᵣ-relation₅[V] lands := by
  unfold lands
  apply Definable.and
  · apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·))
      · infer_instance
      apply DefinableFunction₁.comp (F := ht); infer_instance
    apply DefinableRel₃.comp (P := level)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · apply DefinableFunction₄.comp (F := Internal.run)
      · infer_instance
      · apply DefinableFunction₁.comp (F := graph)
        apply DefinableFunction₁.comp (F := worldOf); infer_instance
      · infer_instance
      apply DefinableFunction₃.comp (F := GroundCode.entry) <;> infer_instance
    apply DefinableFunction₃.comp (F := GroundCode.entry) <;> infer_instance
  apply DefinableRel₃.comp (P := leq)
  · apply DefinableFunction₁.comp (F := worldOf); infer_instance
  · apply DefinableFunction₄.comp (F := Internal.run)
    · infer_instance
    · apply DefinableFunction₁.comp (F := graph)
      apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · infer_instance
    apply DefinableFunction₃.comp (F := GroundCode.entry)
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := ht); infer_instance
  apply DefinableFunction₃.comp (F := GroundCode.entry)
  · infer_instance
  · infer_instance
  apply DefinableFunction₁.comp (F := ht); infer_instance

def tupleImage (o n X q v : V) :=
  (((tailAt v n) = 0) ∧ (∀ i, ((i < n) → ((item v i) = (send o (π₁ X) (π₁ (π₂ X)) (π₂ (π₂ X)) (item q i))))))

instance tupleImage_def : ℒₒᵣ-relation₅[V] tupleImage := by
  unfold tupleImage
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₂.comp (F := tailAt) <;> infer_instance
    infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₂.comp (F := item) <;> infer_instance
  apply DefinableFunction₅.comp (F := send)
  · infer_instance
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  · apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableFunction₂.comp (F := item) <;> infer_instance

def durableTest (D : V) (o b p T E : V) :=
  (∀ W, ((GroundCode.column o (ht o) W) → (∀ k, (∀ f, ((permitted o k f) → ((lands o k f T W) → (∀ v, ((tupleImage o (width D (π₂ p)) ⟪(code (worldOf o) k f),⟪T,W⟫⟫ (π₁ E) v) → (persists o b p W ⟪v,(send o (code (worldOf o) k f) T W (π₂ E))⟫)))))))))

instance durableTest_def (D : V) : ℒₒᵣ-relation₅[V] (durableTest D) := by
  unfold durableTest
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₃.comp (P := GroundCode.column)
    · infer_instance
    · apply DefinableFunction₁.comp (F := ht); infer_instance
    infer_instance
  apply Definable.all
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₃.comp (P := permitted) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel₅.comp (P := lands) <;> infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₅.comp (P := tupleImage)
    · infer_instance
    · apply DefinableFunction₂.comp (F := width)
      · infer_instance
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    · apply DefinableFunction₂.comp (F := pair)
      · apply DefinableFunction₃.comp (F := code)
        · apply DefinableFunction₁.comp (F := worldOf); infer_instance
        · infer_instance
        infer_instance
      apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    infer_instance
  apply DefinableRel₅.comp (P := persists)
  · infer_instance
  · infer_instance
  · infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₅.comp (F := send)
  · infer_instance
  · apply DefinableFunction₃.comp (F := code)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · infer_instance
    infer_instance
  · infer_instance
  · infer_instance
  apply DefinableFunction₁.comp (F := pi₂); infer_instance


end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
