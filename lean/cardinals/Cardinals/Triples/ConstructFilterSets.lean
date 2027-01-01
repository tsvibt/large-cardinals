module

public import Cardinals.Triples.ConstructPermuteSets

/-! Projections of relation outputs and atomic tests on pairs of relations. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

set_option maxHeartbeats 3000000

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
variable {r s x y z t : V}

/-- Project the first component of each pair-valued output of a relation. -/
def leftGraph (r : V) : V :=
  SetTheory.sep (fields r ×ˢ fields (fields r))
    (fun t => ∃ x y z, ⟨x,y,z⟩ₖ ∈ r ∧ t = ⟨x,y⟩ₖ)

theorem mem_leftGraph_iff :
    t ∈ leftGraph r ↔ ∃ x y z, ⟨x,y,z⟩ₖ ∈ r ∧ t = ⟨x,y⟩ₖ := by
  rw [leftGraph,mem_sep_iff]
  apply and_iff_right_of_imp
  rintro ⟨x,y,z,h,rfl⟩
  obtain ⟨hx,hy,_⟩ := triple_fields h
  exact kpair_mem_iff.mpr ⟨hx,hy⟩

@[simp] theorem pair_mem_leftGraph :
    ⟨x,y⟩ₖ ∈ leftGraph r ↔ ∃ z, ⟨x,y,z⟩ₖ ∈ r := by
  rw [mem_leftGraph_iff]
  constructor
  · rintro ⟨a,b,c,h,e⟩
    obtain ⟨rfl,rfl⟩ := kpair_iff.mp e
    exact ⟨c,h⟩
  rintro ⟨z,h⟩
  exact ⟨x,y,z,h,rfl⟩

/-- Project the second component of each pair-valued output of a relation. -/
def rightGraph (r : V) : V :=
  SetTheory.sep (fields r ×ˢ fields (fields r))
    (fun t => ∃ x y z, ⟨x,y,z⟩ₖ ∈ r ∧ t = ⟨x,z⟩ₖ)

theorem mem_rightGraph_iff :
    t ∈ rightGraph r ↔ ∃ x y z, ⟨x,y,z⟩ₖ ∈ r ∧ t = ⟨x,z⟩ₖ := by
  rw [rightGraph,mem_sep_iff]
  apply and_iff_right_of_imp
  rintro ⟨x,y,z,h,rfl⟩
  obtain ⟨hx,_,hz⟩ := triple_fields h
  exact kpair_mem_iff.mpr ⟨hx,hz⟩

@[simp] theorem pair_mem_rightGraph :
    ⟨x,z⟩ₖ ∈ rightGraph r ↔ ∃ y, ⟨x,y,z⟩ₖ ∈ r := by
  rw [mem_rightGraph_iff]
  constructor
  · rintro ⟨a,b,c,h,e⟩
    obtain ⟨rfl,rfl⟩ := kpair_iff.mp e
    exact ⟨b,h⟩
  rintro ⟨y,h⟩
  exact ⟨x,y,z,h,rfl⟩

/-- Inputs with outputs in the membership relation. -/
def filterMem (r s : V) : V :=
  SetTheory.sep (fields r)
    (fun x => ∃ y z, ⟨x,y⟩ₖ ∈ r ∧ ⟨x,z⟩ₖ ∈ s ∧ y ∈ z)

@[simp] theorem mem_filterMem :
    x ∈ filterMem r s ↔ ∃ y z, ⟨x,y⟩ₖ ∈ r ∧ ⟨x,z⟩ₖ ∈ s ∧ y ∈ z := by
  rw [filterMem,mem_sep_iff]
  apply and_iff_right_of_imp
  rintro ⟨y,z,h,_⟩
  exact mem_sUnion_sUnion_of_kpair_mem_left h

/-- Inputs with a common output. -/
def filterEq (r s : V) : V :=
  SetTheory.sep (fields r)
    (fun x => ∃ y, ⟨x,y⟩ₖ ∈ r ∧ ⟨x,y⟩ₖ ∈ s)

theorem mem_filterEq_single :
    x ∈ filterEq r s ↔ ∃ y, ⟨x,y⟩ₖ ∈ r ∧ ⟨x,y⟩ₖ ∈ s := by
  rw [filterEq,mem_sep_iff]
  apply and_iff_right_of_imp
  rintro ⟨y,h,_⟩
  exact mem_sUnion_sUnion_of_kpair_mem_left h

@[simp] theorem mem_filterEq :
    x ∈ filterEq r s ↔ ∃ y z, ⟨x,y⟩ₖ ∈ r ∧ ⟨x,z⟩ₖ ∈ s ∧ y = z := by
  rw [mem_filterEq_single]
  constructor
  · rintro ⟨y,h,k⟩
    exact ⟨y,y,h,k,rfl⟩
  rintro ⟨y,z,h,k,rfl⟩
  exact ⟨y,h,k⟩

end Cardinals.Triples.Construct
end
