module

public import Cardinals.Triples.RetainLedger

/-!
# Simultaneous transport, including shared names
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

variable {P E G : V}

def Carries (D P m T E U G : V) (g : Word A) :=
  ∀ i < m,
    tupleOf G i = (par A D (depthOf P i)).push g (point A.t T 0) (point A.t U 0) (tupleOf E i) ∧
    labelOf G i = A.L.push g (point A.t T 0) (point A.t U 0) (labelOf E i)

theorem array_move (D P m T E U : V) (g : Word A) :
    ∃ G, Carries A D P m T E U G g := by
  have := moved_def A.L
  have := depthOf_def P
  have := tupleOf_def (V := V)
  have := labelOf_def (V := V)
  have := transfer_label_def A
  have ar : ℒₒᵣ-relation[V] (fun i p =>
      p = ⟪transferTuple A D (depthOf P i) T U g.length g.code (tupleOf E i),
           transferLabel A T U g.length g.code (labelOf E i)⟫) := by
    unfold transferTuple
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₃.comp (F := moved A.L)
      · apply DefinableFunction₂.comp (F := width)
        · infer_instance
        apply DefinableFunction₁.comp (F := depthOf P); infer_instance
      · infer_instance
      apply DefinableFunction₂.comp (F := tupleOf) <;> infer_instance
    apply DefinableFunction₅.comp (F := transferLabel A)
    · infer_instance
    · infer_instance
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := labelOf) <;> infer_instance
  obtain ⟨G,act⟩ := array_choice (n := m) ar (fun _ _ => ⟨_,rfl⟩)
  refine ⟨G,fun i hi => ?_⟩
  unfold tupleOf labelOf
  rw [act i hi,pi₁_pair,pi₂_pair]
  exact ⟨rfl,rfl⟩

theorem ledger_land (old : Ledger A D b P m T E)
    (src : Column A.t A.h T) (dst : Column A.t A.h U) (g : Word A)
    (go : Landing g A.h T U) :
    ∃ G, Ledger A D b P m U G ∧ Carries A D P m T E U G g := by
  obtain ⟨G,moved⟩ := array_move A D P m T E U g
  refine ⟨G,?_,moved⟩
  intro i hi
  rw [(moved i hi).1,(moved i hi).2]
  exact kept_land A (old i hi) src dst g go

theorem ledger_step (old : Ledger A D b P m T E)
    (av : Available A.t A.H A.h A.B T) (step : Edge A.t A.h T U) :
    ∃ G, Ledger A D b P m U G ∧ Carries A D P m T E U G (.unit _ _) := by
  obtain ⟨G,moved⟩ := array_move A D P m T E U (.unit _ _)
  refine ⟨G,?_,moved⟩
  intro i hi
  rw [(moved i hi).1,(moved i hi).2]
  exact kept_step A (old i hi) av step

/-- A parameter pointing to another output still points to that output. -/
theorem sharing {g : Word A} (moved : Carries A D P m T E U G g)
    (hi : i < m) (hj : j < m) (hk : k < width D (depthOf P i))
    (ref : item (tupleOf E i) k = labelOf E j) :
    item (tupleOf G i) k = labelOf G j := by
  rw [(moved i hi).1,(moved j hj).2]
  unfold par
  rw [push_item A.L _ _ _ _ hk,ref]

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
