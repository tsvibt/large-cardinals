module

public import Cardinals.Triples.LabelFields

/-!
# Reading a singleton field from a set of tagged observations

The reading tags occur many times. A projection which requires the
whole observation set to be a mapping would therefore return a default.
Check uniqueness solely at the requested tag.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.LabelsPA
open Language IsMapping
open Cardinals.Triples.Selection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]


variable {a c x i y : V}

def Sole (a i y : V) :=
  ⟪i,y⟫ ∈ data a ∧ ∀ z, ⟪i,z⟫ ∈ data a → z = y

instance sole_def : ℒₒᵣ-relation₃[V] Sole := by
  unfold Sole
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    apply DefinableFunction₁.comp (F := data); infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    apply DefinableFunction₁.comp (F := data); infer_instance
  apply DefinableRel.comp (P := Eq) <;> infer_instance

def fieldAt (a i : V) := open Classical in
  if ex : ∃ y, Sole a i y then Classical.choose ex else 0

theorem field_eq (h : Sole a i y) : fieldAt a i = y := by
  unfold fieldAt
  split
  · rename_i ex
    exact h.2 _ (Classical.choose_spec ex).1
  · rename_i he
    exact (he ⟨_,h⟩).elim

theorem field_iff : y = fieldAt a i ↔ Sole a i y ∨ ((¬∃ z, Sole a i z) ∧ y = 0) := by
  by_cases ex : ∃ z, Sole a i z
  · obtain ⟨z,h⟩ := ex
    rw [field_eq h]
    constructor
    · rintro rfl
      exact .inl h
    rintro (e | e)
    · exact h.2 _ e.1
    exact (e.1 ⟨_,h⟩).elim
  have no : ¬Sole a i y := fun h => ex ⟨_,h⟩
  simp [fieldAt,ex,no]

instance field_def : ℒₒᵣ-function₂[V] fieldAt := by
  have ar : ℒₒᵣ-relation₃[V] (fun y a i => Sole a i y ∨ ((¬∃ z, Sole a i z) ∧ y = 0)) := by
    apply Definable.or
    · apply DefinableRel₃.comp (P := Sole) <;> infer_instance
    apply Definable.and
    · apply Definable.not
      apply Definable.exs
      apply DefinableRel₃.comp (P := Sole) <;> infer_instance
    apply DefinableRel.comp (P := Eq) <;> infer_instance
  exact ar.of_iff fun _ => field_iff

theorem Better.field (h : Better x a c) (hi : 4 ≤ i) :
    fieldAt a i = fieldAt c i := by
  have mem (z : V) : ⟪i,z⟫ ∈ data a ↔ ⟪i,z⟫ ∈ data c :=
    h.2.1 _ (by rw [pi₁_pair]; exact hi)
  have same (z : V) : Sole a i z ↔ Sole c i z := by
    simp only [Sole,mem]
  apply field_iff.mpr
  simp only [← same]
  exact field_iff.mp rfl

end Cardinals.Triples.Code.Internal.LabelsPA
end
