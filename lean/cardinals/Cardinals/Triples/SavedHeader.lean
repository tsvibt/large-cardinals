module

public import Cardinals.Triples.SavedJob

/-!
# Packing the cell, the earlier columns and the parameter slot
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

def face (p : V) := π₁ p
def before (p : V) := π₁ (π₂ p)
def after (p : V) := π₁ (π₂ (π₂ p))
def arg (p : V) := π₂ (π₂ (π₂ p))
def left (p : V) := π₂ (before p)
def right (p : V) := π₂ (after p)
def spine (p : V) := π₂ (face p)

instance face_def : ℒₒᵣ-function₁[V] face := by unfold face; infer_instance
instance before_def : ℒₒᵣ-function₁[V] before := by unfold before; definability
instance after_def : ℒₒᵣ-function₁[V] after := by unfold after; definability
instance arg_def : ℒₒᵣ-function₁[V] arg := by unfold arg; definability
instance left_def : ℒₒᵣ-function₁[V] left := by unfold left before; definability
instance right_def : ℒₒᵣ-function₁[V] right := by unfold right after; definability
instance spine_def : ℒₒᵣ-function₁[V] spine := by unfold spine face; definability

theorem ext {p q : V} (a : face p = face q) (o : before p = before q)
    (d : after p = after q) (u : arg p = arg q) : p = q := by
  have eq : ⟪face p,before p,after p,arg p⟫ = ⟪face q,before q,after q,arg q⟫ := by rw [a,o,d,u]
  simpa only [face,before,after,arg,pair_unpair] using eq

def valid (x p : V) :=
  Active P.D.t x (face p) ∧ Wide.Active P.D.t P.D.h x (before p) ∧
    Wide.Active P.D.t P.D.h x (after p) ∧ Edge P.D.t P.D.h (left p) (right p) ∧
    P.F.valid (coord P.D.t (left p) 0) (arg p)

theorem valid_def : ℒₒᵣ-relation P.valid := by
  have := P.F.defined
  unfold valid
  apply Definable.and
  · apply DefinableRel.comp (P := Active P.D.t)
    · infer_instance
    apply DefinableFunction₁.comp (F := face); infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Wide.Active P.D.t P.D.h)
    · infer_instance
    apply DefinableFunction₁.comp (F := before); infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Wide.Active P.D.t P.D.h)
    · infer_instance
    apply DefinableFunction₁.comp (F := after); infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := Edge P.D.t)
    · infer_instance
    · apply DefinableFunction₁.comp (F := left); infer_instance
    apply DefinableFunction₁.comp (F := right); infer_instance
  apply DefinableRel.comp (P := P.F.valid)
  · apply DefinableFunction₂.comp (F := coord P.D.t)
    · apply DefinableFunction₁.comp (F := left); infer_instance
    infer_instance
  apply DefinableFunction₁.comp (F := arg); infer_instance

def nextLeft (f p : V) := π₂ (Wide.move P.D.t P.D.h f (before p))

def shift (f p : V) :=
  ⟪ArithmeticRecord.move P.D.t f (face p),Wide.move P.D.t P.D.h f (before p),
    Wide.move P.D.t P.D.h f (after p), P.F.send (π₁ (P.word f)) (π₂ (P.word f))
      (coord P.D.t (left p) 0) (coord P.D.t (P.nextLeft f p) 0) (arg p)⟫

theorem shift_face (f p : V) : face (P.shift f p) = ArithmeticRecord.move P.D.t f (face p) := by
  simp only [face,shift,pi₁_pair]

theorem shift_before (f p : V) : before (P.shift f p) = Wide.move P.D.t P.D.h f (before p) := by
  simp only [before,shift,pi₂_pair,pi₁_pair]

theorem shift_after (f p : V) : after (P.shift f p) = Wide.move P.D.t P.D.h f (after p) := by
  simp only [after,shift,pi₂_pair,pi₁_pair]

theorem shift_def : ℒₒᵣ-function₂ P.shift := by
  have := P.F.send_defined
  have := P.word_def
  unfold shift nextLeft
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₂.comp (F := ArithmeticRecord.move P.D.t)
    · infer_instance
    apply DefinableFunction₁.comp (F := face); infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₂.comp (F := Wide.move P.D.t P.D.h)
    · infer_instance
    apply DefinableFunction₁.comp (F := before); infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₂.comp (F := Wide.move P.D.t P.D.h)
    · infer_instance
    apply DefinableFunction₁.comp (F := after); infer_instance
  apply DefinableFunction₅.comp (F := P.F.send)
  · apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := P.word); infer_instance
  · apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := P.word); infer_instance
  · apply DefinableFunction₂.comp (F := coord P.D.t)
    · apply DefinableFunction₁.comp (F := left); infer_instance
    infer_instance
  · apply DefinableFunction₂.comp (F := coord P.D.t)
    · apply DefinableFunction₁.comp (F := pi₂)
      apply DefinableFunction₂.comp (F := Wide.move P.D.t P.D.h)
      · infer_instance
      apply DefinableFunction₁.comp (F := before); infer_instance
    infer_instance
  apply DefinableFunction₁.comp (F := arg); infer_instance

end Job
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
