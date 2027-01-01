module

public import Cardinals.Triples.HistoryRequest

/-!
# Arithmetic lookup of a numeral or an earlier record at the current column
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

def resolve (T x d E i z u : V) :=
  (π₁ z = 0 → u = passLabel A T (pastAt A.h x i) (zget d (π₂ z))) ∧
  (π₁ z ≠ 0 → u = passLabel A (putAt A.h x (π₂ z)) (pastAt A.h x i) (labelOf E (π₂ z)))

theorem resolve_def (T x d : V) : ℒₒᵣ-relation₄ (resolve A T x d) := by
  have := pass_all A
  have := past_def A.h x
  have := put_def A.h x
  have := labelOf_def (V := V)
  unfold resolve
  apply Definable.and
  · apply Definable.imp
    · apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      infer_instance
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₃.comp (F := passLabel A)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pastAt A.h x); infer_instance
    apply DefinableFunction₂.comp (F := zget)
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply Definable.imp
  · apply Definable.not
    apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    infer_instance
  apply DefinableRel.comp (P := Eq)
  · infer_instance
  apply DefinableFunction₃.comp (F := passLabel A)
  · apply DefinableFunction₁.comp (F := putAt A.h x)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  · apply DefinableFunction₁.comp (F := pastAt A.h x); infer_instance
  apply DefinableFunction₂.comp (F := labelOf)
  · infer_instance
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

theorem resolve_old (hz : validRef s i z) (same : ∀ j < i, zget G j = zget E j)
    (hit : resolve A T x d E i z u) : resolve A T x d G i z u := by
  refine ⟨hit.1,fun ne => ?_⟩
  have prev : π₂ z < i := hz.elim (fun h => (ne h.1).elim) (fun h => h.2)
  unfold labelOf
  rw [same _ prev]
  exact hit.2 ne

def linked (T x d P E i q : V) (D : V) :=
  ∀ j < width D (depthOf P i), resolve A T x d E i (refAt P i j) (item q j)

def doneAt (D T x r d P E i : V) :=
  readyAt A D (pastAt A.h x i) (depthOf P i) (tupleOf E i) ∧
  labelOf E i = issued P r i (tupleOf E i) ∧
  linked A T x d P E i (tupleOf E i) D

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
