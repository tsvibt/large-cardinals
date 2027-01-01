module

public import Cardinals.Triples.SequenceTransferSupport

/-! Diagonal hits in the smaller universe. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.AmbientPair

set_option maxHeartbeats 2500000

variable {U W : Type} {Q : Type} [SetStructure U] [SetStructure W] [SetStructure Q]
  [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] [Nonempty Q] [Q↓[ℒₛₑₜ] ⊧* 𝗭]
  {j : U → W} {i : W → Q} {w : W} {D : Q} (p : AmbientPair j i w D)
include p

open Iteration Twins.ClassOrder TwinRegions
variable {κ α b f C : W} {L : Twins.ClassOrder W} {M : Twins.ClassOrder Q}

/-- Every old certified club meets the diagonal above each fixed bound.
The relation supporting a hit, as well as the hit itself, lies in W. -/
theorem club_diagonal (cert : ∀ x : W, L.Certified x → M.Certified (i x))
    (c : L.Certified C) (club : Club (height w) C) :
    ∀ a ∈ height w, ∃ y ∈ C, a ∈ y ∧ L.Through y y := by
  intro a ha
  have lift := p.map_club club
  have old := (p.membership _ _).mpr ha
  rw [← Higher.height_eq p] at lift old
  obtain ⟨y,hy,ay,hit⟩ := p.regions.club_diagonal M (cert C c) lift _ old
  obtain ⟨z,hz,rfl⟩ := p.initial C hy
  exact ⟨z,hz,(p.membership _ _).mp ay,p.transfer_diagonal cert (mem_height.mp (club.1 z hz)).2 hit⟩

/-- No certification of the whole height is required. -/
theorem unbounded_diagonal (cert : ∀ x : W, L.Certified x → M.Certified (i x)) :
    ∀ a ∈ height w, ∃ y ∈ height w, a ∈ y ∧ L.Through y y := by
  intro a ha
  have r := p.regions.unbounded_diagonal M
  rw [Higher.height_eq p] at r
  obtain ⟨y,hy,ay,hit⟩ := r _ ((p.membership _ _).mpr ha)
  obtain ⟨z,hz,rfl⟩ := p.initial _ hy
  exact ⟨z,hz,(p.membership _ _).mp ay,p.transfer_diagonal cert (mem_height.mp hz).2 hit⟩

end Cardinals.Triples.AmbientPair
end
