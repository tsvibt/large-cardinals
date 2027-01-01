module

public import Cardinals.Triples.SavedRead

/-!
# Observations on lower inputs for each sign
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
namespace SavedRecord
open Records OnePair ArithmeticRecord
variable {w B H h x y z u v a p q i j r s f g c b X Y S T U A O W Z m n k : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w}
namespace Job
variable (P : Job V)

def entry (x p j : V) :=
  j = ⟪(4 : V),π₁ (face p)⟫ ∨ j = ⟪(5 : V),atPos P.D.t (face p) 0⟫ ∨ j = ⟪(6 : V),π₂ (face p)⟫ ∨
  ∃ i r s z, j = ⟪i,r,s,z⟫ ∧ r ∈ carrier P.D.w ∧ s ∈ carrier P.D.w ∧
    P.D.K.valid x z ∧ P.D.lower (face p) z ∧ P.answers x p r s z i

theorem entry_def : ℒₒᵣ-relation₃ P.entry := by
  have := P.D.lower_def
  have := P.mark_def P.Y.neg
  have := P.mark_def P.Y.pos
  have := P.D.K.defined
  unfold entry answers
  apply Definable.or
  · apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := face); infer_instance
  apply Definable.or
  · apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₂.comp (F := atPos P.D.t)
    · apply DefinableFunction₁.comp (F := face); infer_instance
    infer_instance
  apply Definable.or
  · apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := face); infer_instance
  iterate 4 apply Definable.exs
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := P.D.K.valid) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := P.D.lower)
    · apply DefinableFunction₁.comp (F := face); infer_instance
    infer_instance
  apply Definable.or
  · apply Definable.and
    · apply DefinableRel.comp (P := Eq) <;> infer_instance
    apply DefinableRel₅.comp (P := P.mark P.Y.neg) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq) <;> infer_instance
  apply DefinableRel₅.comp (P := P.mark P.Y.pos) <;> infer_instance

end Job
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
