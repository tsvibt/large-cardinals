module

public import Cardinals.Triples.SequenceOrderClub
public import Cardinals.Triples.OrdinalRunTotal

/-!
# Certificates for any functional ordinal recursion in the ambient universe
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.OrdinalRun.Functional
open Cardinals.Triples.Iteration

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
variable {κ μ α p f C : V}

open TwinRegions
variable {σ : SetTheorySemisentence 2} {x b A D : V}
variable (h : Functional V σ)
include h

/-- Ordinal recursion need only be single-valued when defined. -/
theorem sequenceOrder : SequenceOrder V (runDef σ) where
  seq f hf := ((run_iff σ f).mp hf).1
  agree f g hf hg _ hi hj :=
    Run.agree h ((run_iff σ f).mp hf) ((run_iff σ g).mp hg) hi hj

theorem certified_iff (x : V) :
    h.sequenceOrder.order.Certified x ↔ ∃ b : V, At σ b x := by
  rw [h.sequenceOrder.certified_iff]
  constructor
  · rintro ⟨f,hf,b,hb,eq⟩
    exact ⟨b,f,(run_iff σ f).mp hf,hb,eq⟩
  rintro ⟨b,f,hf,hb,eq⟩
  exact ⟨f,(run_iff σ f).mpr hf,b,hb,eq⟩

theorem diagonal (r : TwinRegions A D) : h.sequenceOrder.order.Through (height A) (height A) :=
  h.sequenceOrder.diagonal r

theorem club_diagonal (r : TwinRegions A D) (hit : At σ b C) (club : Club (height A) C) :
    ∀ a ∈ height A, ∃ i ∈ C, a ∈ i ∧ h.sequenceOrder.order.Through i i :=
  r.club_diagonal h.sequenceOrder.order ((h.certified_iff _).mpr ⟨b,hit⟩) club

end Cardinals.Triples.OrdinalRun.Functional
end
