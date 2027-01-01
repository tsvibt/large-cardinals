module

public import Cardinals.Triples.AmbientPair

/-! The middle structure is transitive and full on power sets in the ambient structure. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.AmbientPair

variable {U W : Type} {Q : Type*} [SetStructure U] [SetStructure W] [SetStructure Q]
  [Nonempty Q] [Q↓[ℒₛₑₜ] ⊧* 𝗭]
  {j : U → W} {i : W → Q} {w : W} {D : Q} (p : AmbientPair j i w D)
include p

theorem initial (x : W) {y : Q} (hy : y ∈ i x) : ∃ t ∈ x, i t = y := by
  have ix := (p.code (i x)).mpr ⟨x,rfl⟩
  obtain ⟨t,rfl⟩ := (p.code y).mp (p.regions.larger_transitive.transitive _ ix _ hy)
  exact ⟨t,(p.membership t x).mp hy,rfl⟩

theorem subset_iff (x y : W) : i x ⊆ i y ↔ x ⊆ y := by
  refine ⟨fun sub t ht => (p.membership t y).mp (sub _ ((p.membership t x).mpr ht)),?_⟩
  intro sub v hv
  obtain ⟨t,ht,rfl⟩ := p.initial x hv
  exact (p.membership t y).mpr (sub t ht)

variable [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭]

theorem power (x : W) : i (℘ x) = ℘ (i x) := by
  apply mem_ext_iff.mpr
  intro y
  constructor
  · intro hy
    obtain ⟨t,ht,rfl⟩ := p.initial _ hy
    exact mem_power_iff.mpr ((p.subset_iff t x).mpr (mem_power_iff.mp ht))
  intro hy
  have ix := (p.code (i x)).mpr ⟨x,rfl⟩
  have powerD := p.regions.larger_power _ ix
  obtain ⟨t,rfl⟩ := (p.code y).mp (p.regions.larger_transitive.transitive _ powerD _ hy)
  exact (p.membership _ _).mpr (mem_power_iff.mpr ((p.subset_iff t x).mp (mem_power_iff.mp hy)))

end Cardinals.Triples.AmbientPair
end
