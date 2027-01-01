module

public import Cardinals.Triples.SelectionIteration
public import Cardinals.Triples.SelectionOpen

/-!
# A fair arithmetic schedule

At stage ⟪r,k⟫ try request r. If any open extension solves the request,
choose the least code of such an extension. Otherwise keep the current state.
Every request recurs above every internal bound.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection
open Language

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def Least (P : M → Prop) (y : M) : Prop := P y ∧ ∀ i < y, ¬P i

theorem Least.unique {P : M → Prop} {x y : M} (a : Least P x) (b : Least P y) : x = y :=
  le_antisymm (le_of_not_gt fun h => a.2 _ h b.1) (le_of_not_gt fun h => b.2 _ h a.1)

theorem least_arith {P : M → Prop} (d : ℒₒᵣ-predicate P) (e : ∃ i, P i) :
    ∃ y, Least P y := by
  by_contra hn
  have no : ∀ n : M, ∀ i < n, ¬P i := by
    refine Descent.induction ?_ (by simp) ?_
    · apply Definable.all
      apply Definable.imp
      · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
      apply Definable.not
      apply DefinablePred.comp (P := P)
      infer_instance
    intro j ih i hi
    rcases (lt_succ_iff_le.mp hi).lt_or_eq with lt | rfl
    · exact ih i lt
    · exact fun h => hn ⟨i,h,ih⟩
  obtain ⟨i,hi⟩ := e
  exact no (i+1) i (lt_add_one i) hi

structure Plan (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] extends Trials M where
  solved : M → M → M → Prop
  solvedDef : ℒₒᵣ-relation₃ solved

namespace Plan
variable (A : Plan M)

def option (r s t : M) : Prop := Extends s t ∧ A.Open t ∧ A.solved r s t

instance option_def : ℒₒᵣ-relation₃ A.option := by
  have := A.solvedDef
  unfold option
  apply Definable.and
  · apply DefinableRel.comp (P := Extends) <;> infer_instance
  apply Definable.and
  · apply DefinablePred.comp (P := A.Open)
    infer_instance
  · apply DefinableRel₃.comp (P := A.solved) <;> infer_instance

def allowed (i s t : M) : Prop :=
  A.option (π₁ i) s t ∨ (t = s ∧ ¬∃ u, A.option (π₁ i) s u)

instance allowed_def : ℒₒᵣ-relation₃ A.allowed := by
  have : ℒₒᵣ-function₁[M] pi₁ :=
    FFL.FirstOrder.Defined.to_definable ⟨pi₁_defined.df⟩
  unfold allowed
  apply Definable.or
  · apply DefinableRel₃.comp (P := A.option)
    · apply DefinableFunction₁.comp (F := pi₁)
      infer_instance
    all_goals infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq) <;> infer_instance
  apply Definable.not
  apply Definable.exs
  apply DefinableRel₃.comp (P := A.option)
  · apply DefinableFunction₁.comp (F := pi₁)
    infer_instance
  all_goals infer_instance

def update (i s : M) : M := Classical.epsilon (Least (A.allowed i s))

theorem update_least (i s : M) : Least (A.allowed i s) (A.update i s) := by
  apply Classical.epsilon_spec
  apply least_arith
  · apply DefinableRel₃.comp (P := A.allowed) <;> infer_instance
  by_cases h : ∃ t, A.option (π₁ i) s t
  · obtain ⟨t,ok⟩ := h
    exact ⟨t,Or.inl ok⟩
  exact ⟨s,Or.inr ⟨rfl,h⟩⟩

instance update_def : ℒₒᵣ-function₂ A.update := by
  have g : ℒₒᵣ-relation₃[M] (fun t i s => Least (A.allowed i s) t) := by
    unfold Least
    apply Definable.and
    · apply DefinableRel₃.comp (P := A.allowed) <;> infer_instance
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    apply Definable.not
    apply DefinableRel₃.comp (P := A.allowed) <;> infer_instance
  exact g.of_iff (fun v => show v 0 = A.update (v 1) (v 2) ↔ _ from
    ⟨fun eq => eq.symm ▸ A.update_least (v 1) (v 2),fun h => h.unique (A.update_least _ _)⟩)

def stage (s : M) : M → M := run A.update s

instance stage_def (s : M) : ℒₒᵣ-function₁ (A.stage s) := run_def A.update_def s

theorem stage_zero (s : M) : A.stage s 0 = s := run_zero A.update_def s

theorem stage_step (s i : M) : A.allowed i (A.stage s i) (A.stage s (i+1)) := by
  unfold stage
  rw [run_succ A.update_def]
  exact (A.update_least _ _).1

end Plan
end Cardinals.Triples.Selection
end
