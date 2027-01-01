module

public import Cardinals.Elementary
public import Cardinals.Triples.Positive
public import Cardinals.Triples.Huge

/-! The ordinal height of a transitive elementary range. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Height

set_option maxHeartbeats 2500000

variable {U W : Type*} [SetStructure U] [SetStructure W] [Nonempty U] [Nonempty W]
  [U↓[ℒₛₑₜ] ⊧* 𝗭] [W↓[ℒₛₑₜ] ⊧* 𝗭]

/-- All smaller ordinals are exactly the ordinals of the range.
No external well-foundedness is required. -/
structure Cut (j : U → W) (κ : W) : Prop where
  elementary : Elementary j
  transitive : ∀ u v, v ∈ j u → ∃ z, j z = v
  closed : ∀ u v, v ⊆ j u → ∃ z, j z = v
  ordinals : ∀ v, v ∈ κ ↔ IsOrdinal v ∧ ∃ u, j u = v

variable {j : U → W} {κ : W}

theorem exists_cut (hj : Elementary j)
    (ht : ∀ u v, v ∈ j u → ∃ z, j z = v)
    (hs : ∀ u v, v ⊆ j u → ∃ z, j z = v)
    (w : W) (code : ∀ v : W, v ∈ w ↔ ∃ u, j u = v) :
    ∃ κ, Cut j κ := by
  obtain ⟨κ,hκ⟩ := separation_exists w IsOrdinal (by definability)
  exact ⟨κ,hj,ht,hs,fun v => by rw [hκ,code,and_comm]⟩

namespace Cut

variable (h : Cut j κ)
include h

omit [Nonempty U] [U↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem ordinal : IsOrdinal κ := by
  apply IsOrdinal.of_transitive_of_isOrdinal
  · constructor
    intro v hv z hz
    obtain ⟨o,u,rfl⟩ := (h.ordinals v).mp hv
    exact (h.ordinals z).mpr ⟨IsOrdinal.of_mem hz,h.transitive _ _ hz⟩
  exact fun v hv => ((h.ordinals v).mp hv).1

omit [Nonempty U] [U↓[ℒₛₑₜ] ⊧* 𝗭] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem above (x : U) (o : IsOrdinal x) : j x ∈ κ :=
  (h.ordinals _).mpr ⟨(h.elementary.ordinal_iff x).mp o,x,rfl⟩

theorem omega_mem : ω ∈ κ := by
  simpa only [h.elementary.omega_map] using h.above ω inferInstance

theorem succ_mem {x : W} (hx : x ∈ κ) : succ x ∈ κ := by
  obtain ⟨o,u,rfl⟩ := (h.ordinals x).mp hx
  exact (h.ordinals _).mpr ⟨inferInstance,succ u,h.elementary.succ_map u⟩

theorem limit : Positive.Limit κ := fun x hx => ⟨succ x,h.succ_mem hx,by simp⟩

omit [Nonempty U] [U↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem outside (u : U) : j u ≠ κ := by
  intro e
  exact mem_irrefl κ ((h.ordinals _).mpr ⟨h.ordinal,u,e⟩)

theorem power (x : U) : j (℘ x) = ℘ (j x) := by
  simpa [Function.comp_def] using h.elementary power.dfn ![℘ x,x]

theorem product (x y : U) : j (x ×ˢ y) = j x ×ˢ j y := by
  simpa [Function.comp_def] using h.elementary prod.dfn ![x ×ˢ y,x,y]

end Cut

end Cardinals.Triples.Height
end
