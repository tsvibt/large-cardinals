module

public import Cardinals.Triples.SelectionIteration
public import Cardinals.Triples.MatrixFrame

/-!
# Internally long assignment tuples

A binder appends on the right. Index zero is therefore the right
projection. Iterating the left projection is arithmetic in both
the tuple and the index, including nonstandard indices.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 2000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {n i a v : V}

def peel (_i a : V) := π₁ a

instance peel_def : ℒₒᵣ-function₂[V] peel := by
  unfold peel
  apply DefinableFunction₁.comp (F := pi₁); infer_instance

def tailAt (a i : V) := Selection.run peel a i

instance tailAt_def : ℒₒᵣ-function₂[V] tailAt := by
  have ar : ℒₒᵣ-relation₃[V] (fun v a i =>
      ∃ x, (zget x 0 = a ∧ ∀ j < i, zget x (j+1) = peel j (zget x j)) ∧
        v = zget x i) := by
    apply Definable.exs
    apply Definable.and
    · apply Definable.and
      · apply DefinableRel.comp (P := Eq)
        · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
        infer_instance
      apply Definable.all
      apply Definable.imp
      · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
      apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₂.comp (F := zget)
        · infer_instance
        apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
      apply DefinableFunction₂.comp (F := peel)
      · infer_instance
      apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  exact ar.of_iff fun v => run_iff peel_def (v 1) (v 2) (v 0)

theorem tail_zero (a : V) : tailAt a 0 = a := Selection.run_zero peel_def a

theorem tail_next (a i : V) : tailAt a (i+1) = π₁ (tailAt a i) :=
  Selection.run_succ peel_def a i

theorem tail_shift (a : V) : ∀ i : V, tailAt a (i+1) = tailAt (π₁ a) i := by
  refine Descent.induction ?_ ?_ ?_
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₂.comp (F := tailAt)
      · infer_instance
      apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    apply DefinableFunction₂.comp (F := tailAt) <;> infer_instance
  · rw [tail_next,tail_zero,tail_zero]
  intro i ih
  rw [tail_next a (i+1),ih,tail_next]

def item (a i : V) := π₂ (tailAt a i)

instance item_def : ℒₒᵣ-function₂[V] item := by
  unfold item
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₂.comp (F := tailAt) <;> infer_instance

theorem item_zero (a : V) : item a 0 = π₂ a := by rw [item,tail_zero]

theorem item_shift (a i : V) : item a (i+1) = item (π₁ a) i := by
  unfold item
  rw [tail_shift]

theorem split_all {P : V → Prop} :
    (∀ i < n+1, P i) ↔ (∀ i < n, P (i+1)) ∧ P 0 := by
  constructor
  · exact fun h => ⟨fun i hi => h _ (add_lt_add_left hi 1),h _ (le_iff_lt_succ.mp zero_le)⟩
  rintro ⟨more,first⟩ i hi
  rcases zero_or_succ i with rfl | ⟨j,rfl⟩
  · exact first
  exact more _ (lt_iff_succ_le.mpr (lt_succ_iff_le.mp hi))

theorem unique : ∀ n : V, ∀ a v : V, tailAt a n = 0 → tailAt v n = 0 →
    (∀ i < n, item a i = item v i) → a = v := by
  refine Descent.induction ?_ ?_ ?_
  · apply Definable.all
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₂.comp (F := tailAt) <;> infer_instance
      infer_instance
    apply Definable.imp
    · apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₂.comp (F := tailAt) <;> infer_instance
      infer_instance
    apply Definable.imp
    · apply Definable.all
      apply Definable.imp
      · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
      apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₂.comp (F := item) <;> infer_instance
      apply DefinableFunction₂.comp (F := item) <;> infer_instance
    apply DefinableRel.comp (P := Eq) <;> infer_instance
  · intro a v ha hv _
    rw [tail_zero] at ha hv
    exact ha.trans hv.symm
  intro n ih a v ha hv h
  rw [tail_shift] at ha hv
  rw [split_all,item_zero,item_zero] at h
  have e := ih _ _ ha hv (fun i hi => by simpa only [item_shift] using h.1 i hi)
  exact (pair_unpair a).symm.trans ((congrArg₂ pair e h.2).trans (pair_unpair v))

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
