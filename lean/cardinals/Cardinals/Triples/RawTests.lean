module

public import Cardinals.Triples.RawGeometry

/-!
# Numerical rejection and qualification on a varying trial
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

def send (o f S U a : V) :=
  (jump (worldOf o) f (GroundCode.entry o S 0) (GroundCode.entry o U 0) a)

instance send_def : Language.DefinableFunction₅ ℒₒᵣ (send (V := V)) := by
  unfold send
  apply DefinableFunction₅.comp (F := jump)
  · apply DefinableFunction₁.comp (F := worldOf); infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := GroundCode.entry) <;> infer_instance
  · apply DefinableFunction₃.comp (F := GroundCode.entry) <;> infer_instance
  infer_instance

def triple (o f S U a : V) :=
  ⟪(send o f S U (π₁ a)),⟪(send o f S U (π₁ (π₂ a))),(send o f S U (π₂ (π₂ a)))⟫⟫

instance triple_def : Language.DefinableFunction₅ ℒₒᵣ (triple (V := V)) := by
  unfold triple
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₅.comp (F := send)
    · infer_instance
    · infer_instance
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₅.comp (F := send)
    · infer_instance
    · infer_instance
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableFunction₅.comp (F := send)
  · infer_instance
  · infer_instance
  · infer_instance
  · infer_instance
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

def observed (o j S a : V) :=
  (Answer (worldOf o) (π₁ a) j ⟪(GroundCode.entry o S 1),⟪(GroundCode.entry o S (1 + 1)),⟪(π₁ (π₂ a)),(π₂ (π₂ a))⟫⟫⟫)

instance observed_def : ℒₒᵣ-relation₄[V] observed := by
  unfold observed
  apply DefinableRel₄.comp (P := Answer)
  · apply DefinableFunction₁.comp (F := worldOf); infer_instance
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₃.comp (F := GroundCode.entry) <;> infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₃.comp (F := GroundCode.entry)
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

def reject (o i S a : V) :=
  (¬(∃ f, ((f ∈ (actions (worldOf o))) ∧ (∃ U, ((GroundCode.column o ((1 + 1) + 1) U) ∧ ((fits o f ((1 +
    1) + 1) S U) ∧ (observed o i U (triple o f S U a))))))))

instance reject_def : ℒₒᵣ-relation₄[V] reject := by
  unfold reject
  apply Definable.not
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := actions)
    apply DefinableFunction₁.comp (F := worldOf); infer_instance
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel₃.comp (P := GroundCode.column)
    · infer_instance
    · apply DefinableFunction₂.comp (F := (· + ·))
      · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
      infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel₅.comp (P := fits)
    · infer_instance
    · infer_instance
    · apply DefinableFunction₂.comp (F := (· + ·))
      · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
      infer_instance
    · infer_instance
    infer_instance
  apply DefinableRel₄.comp (P := observed)
  · infer_instance
  · infer_instance
  · infer_instance
  apply DefinableFunction₅.comp (F := triple) <;> infer_instance

def low (o S a : V) :=
  ((¬(∃ f, ((f ∈ (actions (worldOf o))) ∧ (∃ U, ((GroundCode.column o (0 + 1) U) ∧ ((fits o f (0 + 1) S U)
    ∧ (Flagged 0 (send o f S U a)))))))) ∧ (Flagged 1 a))

instance low_def : ℒₒᵣ-relation₃[V] low := by
  unfold low
  apply Definable.and
  · apply Definable.not
    apply Definable.exs
    apply Definable.and
    · apply DefinableRel.comp (P := (· ∈ ·))
      · infer_instance
      apply DefinableFunction₁.comp (F := actions)
      apply DefinableFunction₁.comp (F := worldOf); infer_instance
    apply Definable.exs
    apply Definable.and
    · apply DefinableRel₃.comp (P := GroundCode.column)
      · infer_instance
      · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
      infer_instance
    apply Definable.and
    · apply DefinableRel₅.comp (P := fits)
      · infer_instance
      · infer_instance
      · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
      · infer_instance
      infer_instance
    apply DefinableRel.comp (P := Flagged)
    · infer_instance
    apply DefinableFunction₅.comp (F := send) <;> infer_instance
  apply DefinableRel.comp (P := Flagged) <;> infer_instance

def guarded (o S a : V) :=
  ((low o S a) ∧ (((π₁ a) = (base (worldOf o))) ∨ (GroundCode.position o (Cell.spine a) S 5 (5 + 1))))

instance guarded_def : ℒₒᵣ-relation₃[V] guarded := by
  unfold guarded
  apply Definable.and
  · apply DefinableRel₃.comp (P := low) <;> infer_instance
  apply Definable.or
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := base)
    apply DefinableFunction₁.comp (F := worldOf); infer_instance
  apply DefinableRel₅.comp (P := GroundCode.position)
  · infer_instance
  · apply DefinableFunction₁.comp (F := Cell.spine); infer_instance
  · infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance


end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
