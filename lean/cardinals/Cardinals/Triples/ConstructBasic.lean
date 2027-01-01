module

public import Cardinals.Triples.ConstructOp

/-! Absoluteness of union, set difference and the membership relation restricted to a set. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

set_option maxHeartbeats 2500000

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- The graph of membership with both arguments in x. -/
def memRel (x : V) := SetTheory.sep (x ×ˢ x) (fun t => kpair.π₁ t ∈ kpair.π₂ t)

theorem mem_memRel_iff {x t : V} :
    t ∈ memRel x ↔ ∃ a ∈ x, ∃ b ∈ x, t = ⟨a,b⟩ₖ ∧ a ∈ b := by
  rw [memRel,mem_sep_iff,mem_prod_iff]
  constructor
  · rintro ⟨⟨a,ha,b,hb,rfl⟩,h⟩
    exact ⟨a,ha,b,hb,rfl,by simpa using h⟩
  rintro ⟨a,ha,b,hb,rfl,h⟩
  exact ⟨⟨a,ha,b,hb,rfl⟩,by simpa using h⟩

@[simp] theorem pair_mem_memRel {a b x : V} :
    ⟨a,b⟩ₖ ∈ memRel x ↔ (a ∈ x ∧ b ∈ x) ∧ a ∈ b := by
  simp [memRel]

def memRelForm : SetTheorySemisentence 3 :=
  f“x y z. ∀ t, t ∈ z ↔ ∃ a ∈ x, ∃ b ∈ x, t = !kpair.dfn a b ∧ a ∈ b”

@[simp] theorem memRelForm_iff (x y z : V) :
    (V ⊧/![x,y,z] memRelForm) ↔ z = memRel x := by
  rw [mem_ext_iff]
  simp [memRelForm,mem_memRel_iff]

variable {U W : Type} {Q : Type*} [SetStructure U] [SetStructure W] [SetStructure Q]
  [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] [Nonempty Q] [Q↓[ℒₛₑₜ] ⊧* 𝗭]
  {j : U → W} {i : W → Q} {w : W} {D : Q} (p : AmbientPair j i w D)
include p

theorem map_union (x : W) : i (⋃ˢ x) = ⋃ˢ i x := by
  apply mem_ext_iff.mpr
  intro t
  rw [mem_sUnion_iff]
  constructor
  · intro ht
    obtain ⟨u,hu,rfl⟩ := p.initial _ ht
    obtain ⟨a,ha,h⟩ := mem_sUnion_iff.mp hu
    exact ⟨i a,(p.membership _ _).mpr ha,(p.membership _ _).mpr h⟩
  rintro ⟨v,hv,ht⟩
  obtain ⟨a,ha,rfl⟩ := p.initial _ hv
  obtain ⟨u,hu,rfl⟩ := p.initial _ ht
  exact (p.membership _ _).mpr (mem_sUnion_iff.mpr ⟨a,ha,hu⟩)

theorem map_difference (x y : W) : i (x \ y) = i x \ i y := by
  apply mem_ext_iff.mpr
  intro t
  rw [mem_sdiff_iff]
  constructor
  · intro ht
    obtain ⟨u,hu,rfl⟩ := p.initial _ ht
    rw [p.membership,p.membership]
    exact mem_sdiff_iff.mp hu
  rintro ⟨ht,not⟩
  obtain ⟨u,hu,rfl⟩ := p.initial _ ht
  exact (p.membership _ _).mpr (mem_sdiff_iff.mpr ⟨hu,fun h => not ((p.membership _ _).mpr h)⟩)

theorem map_memRel (x : W) : i (memRel x) = memRel (i x) := by
  apply mem_ext_iff.mpr
  intro t
  constructor
  · intro ht
    obtain ⟨u,hu,rfl⟩ := p.initial _ ht
    obtain ⟨a,ha,b,hb,rfl,h⟩ := mem_memRel_iff.mp hu
    rw [p.map_pair,pair_mem_memRel,p.membership,p.membership,p.membership]
    exact ⟨⟨ha,hb⟩,h⟩
  intro ht
  obtain ⟨u,hu,v,hv,rfl,h⟩ := mem_memRel_iff.mp ht
  obtain ⟨a,ha,rfl⟩ := p.initial _ hu
  obtain ⟨b,hb,rfl⟩ := p.initial _ hv
  exact (p.pair_mem _ _ _).mpr (pair_mem_memRel.mpr ⟨⟨ha,hb⟩,(p.membership _ _).mp h⟩)

end Cardinals.Triples.Construct
end
