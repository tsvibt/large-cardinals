module

public import Cardinals.Triples.InternalChains

/-!
# Internal finite collections of requirements

These constructions allow arbitrary arithmetic defining formulas for
membership and for witness choices. All index bounds and set codes are
inside the given PA model.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection
open Language IsMapping
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Internal separation on an initial segment, using the arithmetic bit codes. -/
theorem finite_part {P : M → Prop} (dp : ℒₒᵣ-predicate P) (k : M) :
    ∃ s : M, ∀ p : M, p ∈ s ↔ p < k ∧ P p := by
  refine Descent.induction (P := fun n => ∃ s : M, ∀ p : M, p ∈ s ↔ p < n ∧ P p) ?_ ?_ ?_ k
  · apply Definable.exs
    apply Definable.all
    apply Definable.biconditional
    · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    · apply DefinablePred.comp (P := P)
      infer_instance
  · exact ⟨∅,by simp⟩
  intro n ih
  obtain ⟨s,mem⟩ := ih
  by_cases hn : P n
  · refine ⟨insert n s, fun p => ?_⟩
    rw [mem_bitInsert_iff,mem,lt_succ_iff_le]
    constructor
    · rintro (rfl | ⟨lt,hp⟩)
      · exact ⟨le_rfl,hn⟩
      · exact ⟨lt.le,hp⟩
    · rintro ⟨le,hp⟩
      exact le.eq_or_lt.imp id (fun lt => ⟨lt,hp⟩)
  · refine ⟨s, fun p => ?_⟩
    rw [mem,lt_succ_iff_le]
    exact ⟨fun h => ⟨h.1.le,h.2⟩, fun h =>
      ⟨h.1.lt_of_ne (fun eq => hn (eq ▸ h.2)),h.2⟩⟩

/-- The witness array itself, increased by one, bounds all its values.
There is no assumption that the witnesses are unique. -/
theorem bounded_image {P : M → M → Prop} (dp : ℒₒᵣ-relation P) (k : M)
    (h : ∀ i < k, ∃ t, P i t) : ∃ b : M, ∀ i < k, ∃ t < b, P i t := by
  obtain ⟨A,ha⟩ := Code.Internal.array_choice dp h
  exact ⟨A+1, fun i hi => ⟨zget A i, lt_succ_iff_le.mpr (Code.get_le A i), ha i hi⟩⟩

theorem finite_range {f : M → M} (df : ℒₒᵣ-function₁ f) (k : M) :
    ∃ s : M, ∀ p : M, p ∈ s ↔ ∃ i < k, p = f i := by
  have graph : ℒₒᵣ-relation[M] (fun i t => t = f i) := by
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    · apply DefinableFunction₁.comp (F := f)
      infer_instance
  obtain ⟨b,bound⟩ := bounded_image graph k (fun _ _ => ⟨_,rfl⟩)
  have rangeDef : ℒₒᵣ-predicate[M] (fun p => ∃ i < k, p = f i) := by
    apply Definable.exs
    apply Definable.and
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    · apply DefinableRel.comp (P := fun i t => t = f i) <;> infer_instance
  obtain ⟨s,mem⟩ := finite_part rangeDef b
  refine ⟨s, fun p => (mem p).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨i,hi,rfl⟩
  obtain ⟨_,lt,rfl⟩ := bound i hi
  exact lt

theorem array_range (A k : M) :
    ∃ s : M, ∀ p : M, p ∈ s ↔ ∃ i < k, p = zget A i := by
  apply finite_range
  apply DefinableFunction₂.comp (F := zget) <;> infer_instance

end Cardinals.Triples.Selection
end
