module

public import Cardinals.Triples.TwinsRegions
public import Cardinals.Triples.HeightCardinal

/-! No maps between the smaller height and small sets can violate the size bounds, even in the ambient universe. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples

set_option maxHeartbeats 3200000

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

namespace TwinRegions
open Height
variable {A D X f : V} (h : TwinRegions A D)
include h

theorem subset {Y : V} (hx : X ∈ A) (s : Y ⊆ X) : Y ∈ A :=
  h.transitive.transitive _ (h.power X hx) _ (mem_power_iff.mpr s)

theorem square (hx : X ∈ A) : X ×ˢ X ∈ A := by
  apply h.subset (h.power _ (h.power _ hx))
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod_iff.mp hz
  simp [subset_def,kpair,hx,hy]

theorem no_onto (hx : X ∈ A) (f : V) : ¬ Onto f X (height A) := by
  intro bad
  obtain ⟨R,sub,ranks⟩ := bad.ranks h.ordinal
  have small := h.subset (h.square hx) sub
  have eq := h.compare “k X R. !Ranks.dfn X R k” ![X,R]
    (Fin.cases hx (Fin.cases small (fun i => Fin.elim0 i)))
  have other : Ranks X R (height D) := by
    simpa using eq.mp (by simpa using ranks)
  have ne := h.lt
  rw [ranks.unique other] at ne
  exact mem_irrefl _ ne

theorem no_injection (hx : X ∈ A) : ¬CardLE (height A) X := by
  rintro ⟨g,hg,inj⟩
  obtain ⟨r,hr⟩ := inverse_onto hg inj
  exact h.no_onto (h.subset hx (range_subset_of_mem_function hg)) r hr

theorem uncountable : Huge.UncountableCardinal (height A) := by
  refine ⟨h.ordinal,h.omega_mem,?_⟩
  rintro b hb ⟨g,hg,_,hr⟩
  exact h.no_onto (mem_height.mp hb).1 g (Onto.of_range hg hr)
end TwinRegions

end Cardinals.Triples
end
