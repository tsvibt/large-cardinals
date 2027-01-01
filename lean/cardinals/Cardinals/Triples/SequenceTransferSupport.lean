module

public import Cardinals.Triples.SequenceTransfer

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

/-- The bounded part of any ambient relation comes from the smaller universe,
by fullness on the power set of the rectangle. -/
theorem pull_relation (R : Q) (X Y : W) :
    ∃ S : W, ∀ x y : W, ⟨x,y⟩ₖ ∈ S ↔ (x ∈ X ∧ y ∈ Y) ∧ ⟨i x,i y⟩ₖ ∈ R := by
  have mem : i (X ×ˢ Y) ∩ R ∈ i (℘ (X ×ˢ Y)) := by
    rw [p.power,mem_power_iff]
    exact fun _ hz => (mem_inter_iff.mp hz).1
  obtain ⟨S,_,e⟩ := p.initial _ mem
  refine ⟨S,fun x y => ?_⟩
  rw [← p.pair_mem,e,mem_inter_iff,p.pair_mem,kpair_mem_iff]

/-- A supporting relation descends on any pair of ordinals. Every step
strictly decreases both coordinates, so bounding them loses no witnesses. -/
theorem transfer_through (cert : ∀ x : W, L.Certified x → M.Certified (i x))
    (ok : IsOrdinal κ) (oa : IsOrdinal α) (high : M.Through (i κ) (i α)) : L.Through κ α := by
  obtain ⟨R,hit,supp⟩ := high
  obtain ⟨S,mem⟩ := p.pull_relation R (succ κ) (succ α)
  refine ⟨S,(mem _ _).mpr ⟨⟨mem_succ_self _,mem_succ_self _⟩,hit⟩,?_⟩
  intro x a pair
  obtain ⟨⟨hx,ha⟩,seen⟩ := (mem _ _).mp pair
  obtain ⟨good,advance⟩ := supp _ _ seen
  refine ⟨p.transfer_good cert good,?_⟩
  intro b hb C c club
  obtain ⟨y,hy,byy,next⟩ := advance _ ((p.membership _ _).mpr hb) _ (cert _ c) (p.map_club club)
  obtain ⟨z,hz,rfl⟩ := p.initial _ hy
  have ok' : IsOrdinal (succ κ) := inferInstance
  have oa' : IsOrdinal (succ α) := inferInstance
  exact ⟨z,hz,(p.membership _ _).mp byy,(mem _ _).mpr
    ⟨⟨ok'.transitive _ hx _ (club.1 z hz),oa'.transitive _ ha _ hb⟩,next⟩⟩

theorem transfer_diagonal (cert : ∀ x : W, L.Certified x → M.Certified (i x))
    (ok : IsOrdinal κ) (high : M.Through (i κ) (i κ)) : L.Through κ κ :=
  p.transfer_through cert ok ok high

theorem through_height (cert : ∀ x : W, L.Certified x → M.Certified (i x)) :
    L.Through (height w) (height w) := by
  have o := p.regions.ordinal
  have high := p.regions.through_height M
  rw [Higher.height_eq p] at o high
  exact p.transfer_diagonal cert ((Higher.ordinal_iff p _).mp o) high

end Cardinals.Triples.AmbientPair
end
