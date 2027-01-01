module

public import Cardinals.Triples.ClauseDelivery

/-!
# Preserving all earlier names below each record boundary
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

def cuts (s m w I : V) :=
  ∀ i < m, ∀ j < s+1+i, ¬leq w (boundary (zget I (s+1+i))) (π₁ (zget I j))

def separated (s m : V) : Condition V m (s+1+m) where
  holds A _ _ F₀ := Names A (s+1+m) F₀.col F₀.names ∧ cuts s m A.w F₀.names
  carry := by
    intro M D b F₀ F₁ g go old
    constructor
    · intro i hi
      rw [go.names i hi]
      exact go.move.label (old.1 i hi)
    intro i hi j hj
    have y := add_lt_add_right hi (s+1)
    rw [go.names _ y,go.names _ (hj.trans y)]
    exact go.move.lower (old.1 _ y) (old.1 _ (hj.trans y)) (old.2 i hi j hj)

theorem cuts_def (s m : V) : ℒₒᵣ-relation[V] (cuts s m) := by
  unfold cuts
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·))
    · infer_instance
    apply DefinableFunction₂.comp (F := (· + ·))
    · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    infer_instance
  apply Definable.not
  apply DefinableRel₃.comp (P := leq)
  · infer_instance
  · apply DefinableFunction₁.comp (F := boundary)
    apply DefinableFunction₂.comp (F := zget)
    · infer_instance
    apply DefinableFunction₂.comp (F := (· + ·))
    · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    infer_instance
  apply DefinableFunction₁.comp (F := pi₁)
  apply DefinableFunction₂.comp (F := zget) <;> infer_instance

variable (R : V → V → Prop) (ar : ℒₒᵣ-relation R) (D s m : V)
    (P : V → V) (req : ∀ d, RequestsAt N s m d (P d))

def orderedTest : Test R ar N D ((initial s m P req).both (separated s m)) where
  check o b T X I := (historyTest R ar D s m P req).check o b T X I ∧ cuts s m (worldOf o) I
  defined := by
    have := cuts_def s m
    apply Definable.and
    · exact (historyTest R ar D s m P req).defined
    apply DefinableRel.comp (P := cuts s m)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    infer_instance
  correct := by
    intro o t hb hi b T G E I run
    rw [(historyTest R ar D s m P req).correct o t hb hi b T G E I run]
    exact and_congr_right fun _ => ⟨fun h => ⟨run.names,h⟩,fun h => h.2⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
