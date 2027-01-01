module

public import Cardinals.Triples.TwinsRegions
public import Cardinals.Triples.SequenceOrder

/-!
# Diagonal club reflection for coherent enumerations in Zermelo theory
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.SequenceOrder
open Cardinals.Triples.Iteration

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
variable {κ μ α p f C : V}

open TwinRegions
variable {P : SetTheorySemisentence 1} {A D : V}
variable (h : SequenceOrder V P) (r : TwinRegions A D)
include h r

theorem diagonal : h.order.Through (height A) (height A) :=
  r.through_height h.order

theorem unbounded : ∀ a ∈ height A, ∃ i ∈ height A, a ∈ i ∧ h.order.Through i i :=
  r.unbounded_diagonal h.order

/-- Every club occurring in a successful attempt has diagonal hits
arbitrarily high below the smaller height. -/
theorem club_diagonal (hf : V ⊧/![f] P) {i : V} (hi : i ∈ lh f)
    (club : Club (height A) (f ‘ i)) :
    ∀ a ∈ height A, ∃ b ∈ f ‘ i, a ∈ b ∧ h.order.Through b b :=
  r.club_diagonal h.order ((h.certified_iff _).mpr ⟨f,hf,i,hi,rfl⟩) club

theorem through_club (mem : ∃ f : V, (V ⊧/![f] P) ∧ ∃ i ∈ lh f, f ‘ i = C)
    (club : Club (height A) C) :
    ∀ a ∈ height A, ∃ b ∈ C, a ∈ b ∧ h.order.Through b b :=
  r.club_diagonal h.order ((h.certified_iff _).mpr mem) club

end Cardinals.Triples.SequenceOrder
end
