module

public import Cardinals.Triples.HigherInitial
public import Cardinals.Triples.OrdinalRun

/-! The ambient inclusion preserves ordered pairs, products, domains and ranges. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.AmbientPair

set_option maxHeartbeats 2500000

variable {U W : Type} {Q : Type*} [SetStructure U] [SetStructure W] [SetStructure Q]
  [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] [Nonempty Q] [Q↓[ℒₛₑₜ] ⊧* 𝗭]
  {j : U → W} {i : W → Q} {w : W} {D : Q} (p : AmbientPair j i w D)
include p

theorem map_doubleton (x y : W) : i (doubleton x y) = doubleton (i x) (i y) := by
  apply mem_ext_iff.mpr
  intro t
  rw [mem_doubleton_iff]
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := p.initial _ h
    exact (mem_doubleton_iff.mp hu).imp (congrArg i) (congrArg i)
  rintro (rfl | rfl)
  · exact (p.membership _ _).mpr (by simp)
  exact (p.membership _ _).mpr (by simp)

theorem map_pair (x y : W) : i ⟨x,y⟩ₖ = ⟨i x,i y⟩ₖ := by
  unfold kpair
  simp only [pair_eq_doubleton]
  simp only [SetTheory.singleton_def,p.map_doubleton]

theorem pair_mem (x y f : W) : ⟨i x,i y⟩ₖ ∈ i f ↔ ⟨x,y⟩ₖ ∈ f := by
  rw [← p.map_pair,p.membership]

omit [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem components {x y : Q} {f : W} (hit : ⟨x,y⟩ₖ ∈ i f) : (∃ u, i u = x) ∧ (∃ v, i v = y) := by
  obtain ⟨e,_,eq⟩ := p.initial f hit
  have h : doubleton x y ∈ i e := by rw [eq]; simp [kpair,pair_eq_doubleton]
  obtain ⟨d,_,ed⟩ := p.initial _ h
  obtain ⟨u,_,xu⟩ := p.initial d (show x ∈ i d by rw [ed]; simp)
  obtain ⟨v,_,yv⟩ := p.initial d (show y ∈ i d by rw [ed]; simp)
  exact ⟨⟨u,xu⟩,v,yv⟩

theorem map_prod (X Y : W) : i (X ×ˢ Y) = i X ×ˢ i Y := by
  apply mem_ext_iff.mpr
  intro t
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := p.initial _ h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp hv
    rw [p.map_pair,kpair_mem_iff,p.membership,p.membership]
    exact ⟨hx,hy⟩
  intro h
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp h
  obtain ⟨u,hu,rfl⟩ := p.initial _ hx
  obtain ⟨v,hv,rfl⟩ := p.initial _ hy
  exact (p.pair_mem _ _ _).mpr (kpair_mem_iff.mpr ⟨hu,hv⟩)

theorem domain_eq (f : W) : i (domain f) = domain (i f) := by
  apply mem_ext_iff.mpr
  intro t
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := p.initial _ h
    obtain ⟨y,hy⟩ := mem_domain_iff.mp hx
    exact mem_domain_iff.mpr ⟨i y,(p.pair_mem _ _ _).mpr hy⟩
  intro h
  obtain ⟨z,hz⟩ := mem_domain_iff.mp h
  obtain ⟨⟨x,rfl⟩,y,rfl⟩ := p.components hz
  exact (p.membership _ _).mpr (mem_domain_iff.mpr ⟨y,(p.pair_mem _ _ _).mp hz⟩)

theorem range_eq (f : W) : i (range f) = range (i f) := by
  apply mem_ext_iff.mpr
  intro t
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := p.initial _ h
    obtain ⟨x,hx⟩ := mem_range_iff.mp hy
    exact mem_range_iff.mpr ⟨i x,(p.pair_mem _ _ _).mpr hx⟩
  intro h
  obtain ⟨z,hz⟩ := mem_range_iff.mp h
  obtain ⟨⟨x,rfl⟩,y,rfl⟩ := p.components hz
  exact (p.membership _ _).mpr (mem_range_iff.mpr ⟨x,(p.pair_mem _ _ _).mp hz⟩)

end Cardinals.Triples.AmbientPair
end
