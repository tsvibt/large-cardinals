module

public import Cardinals.Triples.HeightRanks

/-! The height is an uncountable cardinal. No ordinal injection from the height into an old set exists. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Height

set_option maxHeartbeats 2500000

variable {U W : Type*} [SetStructure U] [SetStructure W] [Nonempty U] [Nonempty W]
  [U↓[ℒₛₑₜ] ⊧* 𝗭] [W↓[ℒₛₑₜ] ⊧* 𝗭]

/-- Invert on the actual range, without using a choice function. -/
theorem inverse_onto {f X k : W} (hf : f ∈ X ^ k) (hinj : Injective f) :
    ∃ g, Onto g (range f) k := by
  obtain ⟨g,hg⟩ := separation_exists (X ×ˢ k)
    (fun p => ⟨kpair.π₂ p,kpair.π₁ p⟩ₖ ∈ f) (by definability)
  have eq {a x} (h : ⟨a,x⟩ₖ ∈ f) : g ‘ x = a := by
    obtain ⟨ha,hx⟩ := mem_of_mem_functions hf h
    apply Positive.value_at ((hg _).mpr ⟨kpair_mem_iff.mpr ⟨hx,ha⟩,by simpa using h⟩)
    intro b hb
    exact hinj b a x (by simpa using ((hg _).mp hb).2) h
  refine ⟨g,?_,?_⟩
  · intro x hx
    obtain ⟨a,h⟩ := mem_range_iff.mp hx
    rw [eq h]
    exact (mem_of_mem_functions hf h).1
  intro a ha
  obtain ⟨x,_,hit⟩ := exists_of_mem_function hf a ha
  exact ⟨x,mem_range_iff.mpr ⟨a,hit⟩,eq hit⟩

namespace Cut

variable {j : U → W} {κ : W} (h : Cut j κ)
include h

theorem no_injection (X : U) : ¬CardLE κ (j X) := by
  rintro ⟨f,hf,hinj⟩
  obtain ⟨u,hu⟩ := h.closed X (range f) (range_subset_of_mem_function hf)
  obtain ⟨g,hg⟩ := inverse_onto hf hinj
  exact h.no_onto u g (hu.symm ▸ hg)

theorem no_surjection (X : U) (f : W) (hf : f ∈ κ ^ (j X)) : range f ≠ κ :=
  fun hr => h.no_onto X f (Onto.of_range hf hr)

theorem no_power_injection (x : W) (hx : x ∈ κ) : ¬CardLE κ (℘ x) := by
  obtain ⟨_,u,rfl⟩ := (h.ordinals _).mp hx
  rw [← h.power]
  exact h.no_injection _

theorem no_power_surjection (x : W) (hx : x ∈ κ) (f : W) (hf : f ∈ κ ^ (℘ x)) :
    range f ≠ κ := by
  obtain ⟨_,u,rfl⟩ := (h.ordinals _).mp hx
  rw [← h.power] at hf
  exact h.no_surjection _ _ hf

theorem uncountable : Huge.UncountableCardinal κ := by
  refine ⟨h.ordinal,h.omega_mem,?_⟩
  intro b hb
  obtain ⟨_,u,rfl⟩ := (h.ordinals _).mp hb
  rintro ⟨f,hf,_,hr⟩
  exact h.no_surjection u f hf hr

/-- Every set of ordinals in the smaller structure has a strict bound
below the height. -/
theorem bounded_set (X : U) (small : j X ⊆ κ) :
    ∃ d ∈ κ, ∀ a ∈ j X, a ∈ d := by
  have old : j (⋃ˢ X) = ⋃ˢ j X := by
    simpa [Function.comp_def] using h.elementary sUnion.dfn ![⋃ˢ X,X]
  have o : IsOrdinal (⋃ˢ j X) := IsOrdinal.sUnion fun a ha =>
    ((h.ordinals a).mp (small a ha)).1
  refine ⟨_,h.succ_mem ((h.ordinals _).mpr ⟨o,_,old⟩),?_⟩
  intro a ha
  have := ((h.ordinals a).mp (small a ha)).1
  exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (subset_sUnion_of_mem ha))

theorem bounded_old_map {b : W} (f : U) (hf : j f ∈ κ ^ b) :
    ∃ d ∈ κ, ∀ i ∈ b, (j f) ‘ i ∈ d := by
  have old : j (range f) = range (j f) := by
    simpa [Function.comp_def] using h.elementary range.dfn ![range f,f]
  obtain ⟨d,hd,bd⟩ := h.bounded_set (range f) (by rw [old]; exact range_subset_of_mem_function hf)
  rw [old] at bd
  exact ⟨d,hd,fun i hi => bd _ (value_mem_range hf hi)⟩

/-- If internal Choice is available, the remaining condition is regularity.
The injection exclusion above does not use Choice. -/
theorem inaccessible [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    (regular : ∀ b ∈ κ, ∀ f ∈ κ ^ b, ∃ d ∈ κ, ∀ i ∈ b, f ‘ i ∈ d) :
    Iteration.Inaccessible κ := by
  have := h.ordinal
  exact ⟨this,h.omega_mem,regular,fun b hb =>
    (Positive.ordinal_comparison (k := κ) (℘ b)).resolve_left (h.no_power_injection b hb)⟩

end Cut

end Cardinals.Triples.Height
end
