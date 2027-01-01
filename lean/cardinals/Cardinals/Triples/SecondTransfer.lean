module

public import Cardinals.Triples.SecondTower
public import Cardinals.Triples.SequenceTransferSupport

/-! Restrict and pull back a supporting relation on a bounded rectangle. -/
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

/-- A supporting relation descends on any pair of ordinals. Every step
strictly decreases both coordinates, so bounding them loses no witnesses. -/
theorem transfer_second (cert : ∀ x : W, L.Certified x → M.Certified (i x))
    (ok : IsOrdinal κ) (oa : IsOrdinal α) (high : Second M (i κ) (i α)) : Second L κ α := by
  obtain ⟨R,hit,supp⟩ := high
  obtain ⟨S,mem⟩ := p.pull_relation R (succ κ) (succ α)
  refine ⟨S,(mem _ _).mpr ⟨⟨mem_succ_self _,mem_succ_self _⟩,hit⟩,?_⟩
  intro x a pair
  obtain ⟨⟨hx,ha⟩,seen⟩ := (mem _ _).mp pair
  obtain ⟨good,advance⟩ := supp _ _ seen
  have ox : IsOrdinal x := IsOrdinal.of_mem hx
  refine ⟨(L.through_iff x x).mpr (p.transfer_diagonal cert ox
    ((M.through_iff _ _).mp good)),?_⟩
  intro b hb C c club
  obtain ⟨y,hy,byy,next⟩ := advance _ ((p.membership _ _).mpr hb) _ (cert _ c) (p.map_club club)
  obtain ⟨z,hz,rfl⟩ := p.initial _ hy
  have ok' : IsOrdinal (succ κ) := inferInstance
  have oa' : IsOrdinal (succ α) := inferInstance
  exact ⟨z,hz,(p.membership _ _).mp byy,(mem _ _).mpr
    ⟨⟨ok'.transitive _ hx _ (club.1 z hz),oa'.transitive _ ha _ hb⟩,next⟩⟩

theorem transfer_second_diag (cert : ∀ x : W, L.Certified x → M.Certified (i x))
    (ok : IsOrdinal κ) (high : Second M (i κ) (i κ)) : Second L κ κ :=
  p.transfer_second cert ok ok high

theorem second_height (cert : ∀ x : W, L.Certified x → M.Certified (i x)) :
    Second L (height w) (height w) := by
  have o := p.regions.ordinal
  have high := p.regions.second_height M
  rw [Higher.height_eq p] at o high
  exact p.transfer_second_diag cert ((Higher.ordinal_iff p _).mp o) high

/-- Every old certified club meets the diagonal above each fixed bound.
The relation supporting a hit, as well as the hit itself, lies in W. -/
theorem club_second (cert : ∀ x : W, L.Certified x → M.Certified (i x))
    (c : L.Certified C) (club : Club (height w) C) :
    ∀ a ∈ height w, ∃ y ∈ C, a ∈ y ∧ Second L y y := by
  intro a ha
  have lift := p.map_club club
  have old := (p.membership _ _).mpr ha
  rw [← Higher.height_eq p] at lift old
  obtain ⟨y,hy,ay,hit⟩ := p.regions.club_second M (cert C c) lift _ old
  obtain ⟨z,hz,rfl⟩ := p.initial C hy
  exact ⟨z,hz,(p.membership _ _).mp ay,p.transfer_second_diag cert (mem_height.mp (club.1 z hz)).2 hit⟩

/-- No certification of the whole height is required. -/
theorem unbounded_second (cert : ∀ x : W, L.Certified x → M.Certified (i x)) :
    ∀ a ∈ height w, ∃ y ∈ height w, a ∈ y ∧ Second L y y := by
  intro a ha
  have r := p.regions.unbounded_second M
  rw [Higher.height_eq p] at r
  obtain ⟨y,hy,ay,hit⟩ := r _ ((p.membership _ _).mpr ha)
  obtain ⟨z,hz,rfl⟩ := p.initial _ hy
  exact ⟨z,hz,(p.membership _ _).mp ay,p.transfer_second_diag cert (mem_height.mp hz).2 hit⟩

end Cardinals.Triples.AmbientPair
end
