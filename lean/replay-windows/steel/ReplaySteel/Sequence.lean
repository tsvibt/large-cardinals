module
public import DerivedModel.Section3.Closure

@[expose] public section

/-! The passage from a sequence to a limit is entirely internal. -/
open FirstOrder FirstOrder.Language SetModel
namespace ReplaySteel

universe u
variable {V : Type u} [L.Structure V] [IsZFC V]

/-- One graph in the model, defined at every member of the model's ω. -/
def WoodinSequence (f : V) : Prop :=
  IsFunc f omega (ran f) ∧
    (∀ i j, i ∈ (omega : V) → j ∈ (omega : V) → i ∈ j → app f i ∈ app f j) ∧
    ∀ i, i ∈ (omega : V) → IsWoodin (app f i)

theorem WoodinSequence.limit {f : V} (hf : WoodinSequence f) :
    DerivedModel.IsLimWoodin (sUnion (ran f)) := by
  obtain ⟨funf,inc,wd⟩ := hf
  have inlimit (i : V) (hi : i ∈ (omega : V)) : app f i ∈ sUnion (ran f) :=
    mem_sUnion.2 ⟨_,funf.app_mem (succ_mem_omega hi),
      inc i (succ i) hi (succ_mem_omega hi) (mem_succ.2 (.inr rfl))⟩
  have index (δ : V) (hδ : δ ∈ ran f) : ∃ i, i ∈ (omega : V) ∧ δ = app f i := by
    obtain ⟨i,hi⟩ := mem_ran.1 hδ
    have hi' := (opair_mem_prod.1 (funf.1 _ hi)).1
    exact ⟨i,hi',(funf.opair_mem_iff hi').1 hi⟩
  have lim (δ : V) (hδ : δ ∈ ran f) : IsLim δ := by
    obtain ⟨i,hi,rfl⟩ := index δ hδ
    exact (wd i hi).1.1.1
  refine ⟨⟨isOrd_sUnion (fun δ hδ => (lim δ hδ).1),
    ⟨_,inlimit _ empty_mem_omega⟩,?_⟩,?_⟩
  · intro α hα
    obtain ⟨δ,hδ,h⟩ := mem_sUnion.1 hα
    exact mem_sUnion.2 ⟨δ,hδ,(lim δ hδ).2.2 α h⟩
  · intro α hα
    obtain ⟨δ,hδ,h⟩ := mem_sUnion.1 hα
    obtain ⟨i,hi,rfl⟩ := index δ hδ
    exact ⟨_,inlimit i hi,h,wd i hi⟩

theorem WoodinSequence.internal_PD {f : V} (hf : WoodinSequence f) :
    DerivedModel.PD V := DerivedModel.pd_of_isLimWoodin hf.limit

end ReplaySteel
