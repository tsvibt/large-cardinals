module

public import Cardinals.Triples.RawCondition
public import Cardinals.Triples.NamedLocal

/-!
# Arithmetic recognition for arbitrary prescribed internal record histories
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

def previous (s m D P : V) (X I : V) :=
  (∀ i, ((i < m) → (((zget (π₁ X) i) = (zget P i)) ∧ (((labelOf (π₂ X) i) = (zget I ((s + 1) + i))) ∧ (∀
    j, ((j < (width D (depthOf P i))) → (Tokens.refers s I (refAt P i j) (item (tupleOf (π₂ X) i)
    j))))))))

instance previous_def (s m D P : V) : ℒₒᵣ-relation[V] (previous s m D P) := by
  have := labelOf_def (V := V)
  have := tupleOf_def (V := V)
  have := refAt_def P
  have := depthOf_def P
  have := Tokens.refers_def s
  unfold previous
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₂.comp (F := zget)
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      infer_instance
    apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₂.comp (F := labelOf)
      · apply DefinableFunction₁.comp (F := pi₂); infer_instance
      infer_instance
    apply DefinableFunction₂.comp (F := zget)
    · infer_instance
    apply DefinableFunction₂.comp (F := (· + ·))
    · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·))
    · infer_instance
    apply DefinableFunction₂.comp (F := width)
    · infer_instance
    apply DefinableFunction₁.comp (F := depthOf P); infer_instance
  apply DefinableRel₃.comp (P := Tokens.refers s)
  · infer_instance
  · apply DefinableFunction₂.comp (F := refAt P) <;> infer_instance
  apply DefinableFunction₂.comp (F := item)
  · apply DefinableFunction₂.comp (F := tupleOf)
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    infer_instance
  infer_instance

variable (R : V → V → Prop) (ar : ℒₒᵣ-relation R) (D s m : V)
    (P : V → V) (req : ∀ d, RequestsAt N s m d (P d))

def historyTest : Test R ar N D (initial s m P req) where
  check o _ T X I := numerals s o T I ∧ previous s m D (P D) X I
  defined := by
    apply Definable.and
    · apply DefinableRel₄.comp (P := numerals) <;> infer_instance
    apply DefinableRel.comp (P := previous s m D (P D)) <;> infer_instance
  correct := by
    intro o t hb hi b T G E I _
    rw [numerals_iff R ar s t hb hi]
    simp only [previous,pi₁_pair,pi₂_pair]
    rfl

theorem history_room (size : Enough D N) :
    ℒₒᵣ-relation₃ (Tokens.room R N (restrict R ar N D (initial s m P req))) :=
  tested_room R ar N D _ (historyTest R ar D s m P req) size

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
