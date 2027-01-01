module

public import Cardinals.Triples.HeightRank

/-! The smaller structure is exactly the rank level of the larger model at the cut. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Height

set_option maxHeartbeats 2500000

variable {U W : Type*} [SetStructure U] [SetStructure W] [Nonempty U] [Nonempty W]
  [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

open FFL.FirstOrder.SetTheory.Replacement

open FFL.FirstOrder.SetTheory.TransitiveClosure

/-- Rank coverage in ZF. Use internal Foundation in a transitive set,
and collect least ranks by Replacement in a single application. -/
theorem stage_covers (x : W) : ∃ a : W, IsOrdinal a ∧ x ∈ stage a := by
  let T := transClosure ({x} : W)
  obtain ⟨B,bad⟩ := separation_exists T
    (fun y => ¬∃ a : W, IsOrdinal a ∧ y ∈ stage a) (by definability)
  by_contra no
  have : IsNonempty B := ⟨x,(bad x).mpr ⟨self_subset_transClosure x (by simp),no⟩⟩
  obtain ⟨y,hy,first⟩ := foundation B
  obtain ⟨yt,missing⟩ := (bad y).mp hy
  let R (z a : W) := IsOrdinal a ∧ z ∈ stage a ∧ ∀ b, IsOrdinal b → z ∈ stage b → a ⊆ b
  have uniq (z : W) (hz : z ∈ y) : ∃! a, R z a := by
    have covered : ∃ a : W, IsOrdinal a ∧ z ∈ stage a := by
      by_contra failure
      exact first _ ((bad z).mpr ⟨isTransitive_transClosure.transitive _ yt _ hz,failure⟩) hz
    obtain ⟨b,ob,zb⟩ := covered
    obtain ⟨a,za,least⟩ := exists_minimal (fun i => z ∈ stage i)
      (by definability) ⟨⟨b,ob⟩,zb⟩
    refine ⟨a,⟨a.ordinal,za,fun c oc zc => least ⟨c,oc⟩ zc⟩,?_⟩
    intro c hc
    exact subset_antisymm (hc.2.2 _ a.ordinal za) (least ⟨c,hc.1⟩ hc.2.1)
  obtain ⟨A,hA⟩ := replacement_rel_exists_of_mem_existsUnique y R uniq
    (by unfold R; definability)
  have o : IsOrdinal (⋃ˢ A) := by
    apply IsOrdinal.sUnion
    intro a ha
    obtain ⟨_,_,h⟩ := (hA a).mp ha
    exact h.1
  refine missing ⟨succ (⋃ˢ A),inferInstance,(mem_stage inferInstance y).mpr ?_⟩
  intro z hz
  obtain ⟨a,ha,_⟩ := uniq z hz
  have := ha.1
  have sub := subset_sUnion_of_mem ((hA _).mpr ⟨z,hz,ha⟩)
  exact ⟨a,mem_succ_iff.mpr (IsOrdinal.subset_iff.mp sub),ha.2.1⟩

namespace Cut
variable {j : U → W} {κ : W} (h : Cut j κ)
include h

theorem level_iff (v : W) : v ∈ level κ ↔ ∃ u, j u = v := by
  rw [mem_level]
  constructor
  · rintro ⟨b,hb,hv⟩
    obtain ⟨o,a,rfl⟩ := (h.ordinals _).mp hb
    rw [← map_stage h.elementary ((h.elementary.ordinal_iff a).mpr o)] at hv
    exact h.transitive _ _ hv
  rintro ⟨u,rfl⟩
  obtain ⟨a,o,ha⟩ := stage_covers u
  exact ⟨j a,h.above a o,(map_stage h.elementary o) ▸ (h.elementary.mem_iff _ _).mp ha⟩

theorem level_eq {w : W} (code : ∀ v : W, v ∈ w ↔ ∃ u, j u = v) :
    level κ = w :=
  mem_ext_iff.mpr fun v => (h.level_iff v).trans (code v).symm

theorem level_no_injection {X : W} (hx : X ∈ level κ) : ¬CardLE κ X := by
  obtain ⟨u,rfl⟩ := (h.level_iff _).mp hx
  exact h.no_injection u

theorem level_no_surjection {X : W} (hx : X ∈ level κ) (f : W) (hf : f ∈ κ ^ X) :
    range f ≠ κ := by
  obtain ⟨u,rfl⟩ := (h.level_iff _).mp hx
  exact h.no_surjection u f hf

end Cut

end Cardinals.Triples.Height
end
