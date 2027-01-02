module

public import Cardinals.Triples.DiagonalTransfer

/-! External iteration of the binary test. Zero denotes the first diagonal. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples
open Iteration
set_option maxHeartbeats 3000000

namespace Iteration

def test (P : SetTheorySemisentence 2) (T : SetTheorySemisentence 1) :
    ℕ → SetTheorySemisentence 2
  | 0 => P
  | n+1 => throughDef (test P T n) T

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
  {κ α : V}

theorem test_succ (P : SetTheorySemisentence 2) (T : SetTheorySemisentence 1)
    (n : ℕ) (x a : V) :
    (V ⊧/![x,a] (test P T (n+1))) ↔ Through (test P T n) T x a := by
  rw [test, through_iff]

def CertifiedStage (L : Twins.ClassOrder V) (n : ℕ) (x a : V) :=
  V ⊧/![x,a] (test L.throughDef L.cert n)

theorem certified_zero (L : Twins.ClassOrder V) (x a : V) :
    CertifiedStage L 0 x a ↔ L.Through x a := by
  rw [CertifiedStage, test, L.through_iff]

theorem certified_base {L : Twins.ClassOrder V} {n : ℕ} (h : CertifiedStage L n κ κ) :
    L.Through κ κ := by
  induction n with
  | zero => exact (certified_zero L _ _).mp h
  | succ n ih =>
    obtain ⟨R,p,s⟩ := (test_succ _ _ n _ _).mp h
    exact ih (s _ _ p).1

end Iteration

namespace Construct

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
  {κ α : V}

def Stage (n : ℕ) (κ α : V) := V ⊧/![κ,α] (test strongThroughDef allSets n)

theorem stage_zero : Stage 0 κ α ↔ StrongThrough κ α := by
  rw [Stage, test, strongThrough_iff]

theorem stage_one : Stage 1 κ α ↔ SecondThrough κ α := by
  exact test_succ strongThroughDef allSets 0 κ α

theorem unfold_stage (n : ℕ) [IsOrdinal κ] [IsOrdinal α] :
    Stage (n+1) κ α ↔ Stage n κ κ ∧
      ∀ b ∈ α, ∀ C : V, Club κ C → ∃ y ∈ C, b ∈ y ∧ Stage (n+1) y b := by
  simp only [Stage, test_succ]
  simpa [allSets] using (unfold_through (κ := κ) (α := α)
    (test strongThroughDef allSets n) allSets)

theorem unfold_third [IsOrdinal κ] [IsOrdinal α] :
    Stage 2 κ α ↔ SecondThrough κ κ ∧
      ∀ b ∈ α, ∀ C : V, Club κ C → ∃ y ∈ C, b ∈ y ∧ Stage 2 y b := by
  exact (unfold_stage 1).trans (and_congr_left' stage_one)

namespace InnerClub
variable {C : V → Prop} [Nonempty (World C)] [(World C)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {L : Twins.ClassOrder V}
  (c : InnerClub C) (defC : ℒₛₑₜ-predicate C) (cert : ∀ x : V, C x → L.Certified x)

include c defC cert in
theorem stage (n : ℕ) (x : World C) (hit : CertifiedStage L n x.val x.val) : Stage n x x := by
  induction n generalizing x with
  | zero => exact stage_zero.mpr (c.strongDiagonal defC cert (certified_base hit))
  | succ n ih =>
    have ox := (c.inaccessible_of_through cert (certified_base hit)).1
    exact (test_succ _ _ n _ _).mpr (c.transfer_iteration defC cert
      (fun y _ => ih y) ox ox ((test_succ _ _ n _ _).mp hit))

end InnerClub
end Construct

namespace TwinRegions
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
  {A D C : V} (h : TwinRegions A D)
include h

theorem stage_height (L : Twins.ClassOrder V) (n : ℕ) :
    CertifiedStage L n (height A) (height A) := by
  have := h.ordinal
  induction n with
  | zero => exact (certified_zero L _ _).mpr (h.through_height L)
  | succ n ih =>
    exact (test_succ _ _ n _ _).mpr
      (reflect_iteration _ L h.indiscernible h.lt ih)

theorem stage_unbounded (L : Twins.ClassOrder V) (n : ℕ) :
    ∀ a ∈ height A, ∃ i ∈ height A, a ∈ i ∧ CertifiedStage L n i i := by
  intro a ha
  have step := h.indiscernible.one
    “k a. ∃ i ∈ k, a ∈ i ∧ !(test L.throughDef L.cert n) i i” ha
  simp [-mem_height] at step
  exact step.mpr ⟨_,h.lt,ha,h.stage_height L n⟩

theorem stage_club (L : Twins.ClassOrder V) (n : ℕ) (c : L.Certified C)
    (club : Club (height A) C) :
    ∀ a ∈ height A, ∃ i ∈ C, a ∈ i ∧ CertifiedStage L n i i := by
  intro a ha
  let χ : SetTheorySemisentence 2 := “i a. a ∈ i ∧ !(test L.throughDef L.cert n) i i”
  have χ_iff (i : V) : (V ⊧/![i,a] χ) ↔ a ∈ i ∧ CertifiedStage L n i i := by
    simp [χ,CertifiedStage]
  obtain ⟨i,hi,yes⟩ := L.reflects_at h.indiscernible h.lt ha χ
    ((χ_iff _).mpr ⟨ha,h.stage_height L n⟩) c club
  exact ⟨i,hi,(χ_iff i).mp yes⟩

end TwinRegions
namespace AmbientPair
variable {U W : Type} {Q : Type} [SetStructure U] [SetStructure W] [SetStructure Q]
  [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] [Nonempty Q] [Q↓[ℒₛₑₜ] ⊧* 𝗭]
  {j : U → W} {i : W → Q} {w : W} {D : Q} (p : AmbientPair j i w D)
include p

open Iteration Twins.ClassOrder TwinRegions
variable {κ α b f C : W} {L : Twins.ClassOrder W} {M : Twins.ClassOrder Q}

theorem transfer_stage (n : ℕ) (cert : ∀ x : W, L.Certified x → M.Certified (i x))
    (ok : IsOrdinal κ) (high : CertifiedStage M n (i κ) (i κ)) : CertifiedStage L n κ κ := by
  induction n generalizing κ with
  | zero => exact (certified_zero L _ _).mpr (p.transfer_diagonal cert ok (certified_base high))
  | succ n ih =>
    exact (test_succ _ _ n _ _).mpr (p.transfer_iteration
      (fun _ ox => ih ox) cert ok ok ((test_succ _ _ n _ _).mp high))

theorem stage_height (n : ℕ) (cert : ∀ x : W, L.Certified x → M.Certified (i x)) :
    CertifiedStage L n (height w) (height w) := by
  have o := p.regions.ordinal
  have high := p.regions.stage_height M n
  rw [Higher.height_eq p] at o high
  exact p.transfer_stage n cert ((Higher.ordinal_iff p _).mp o) high

/-- Every old certified club meets the diagonal above each fixed bound.
The relation supporting a hit, as well as the hit itself, lies in W. -/
theorem stage_club (n : ℕ) (cert : ∀ x : W, L.Certified x → M.Certified (i x))
    (c : L.Certified C) (club : Club (height w) C) :
    ∀ a ∈ height w, ∃ y ∈ C, a ∈ y ∧ CertifiedStage L n y y := by
  intro a ha
  have lift := p.map_club club
  have old := (p.membership _ _).mpr ha
  rw [← Higher.height_eq p] at lift old
  obtain ⟨y,hy,ay,hit⟩ := p.regions.stage_club M n (cert C c) lift _ old
  obtain ⟨z,hz,rfl⟩ := p.initial C hy
  exact ⟨z,hz,(p.membership _ _).mp ay,p.transfer_stage n cert (mem_height.mp (club.1 z hz)).2 hit⟩

/-- No certification of the whole height is required. -/
theorem stage_unbounded (n : ℕ) (cert : ∀ x : W, L.Certified x → M.Certified (i x)) :
    ∀ a ∈ height w, ∃ y ∈ height w, a ∈ y ∧ CertifiedStage L n y y := by
  intro a ha
  have r := p.regions.stage_unbounded M n
  rw [Higher.height_eq p] at r
  obtain ⟨y,hy,ay,hit⟩ := r _ ((p.membership _ _).mpr ha)
  obtain ⟨z,hz,rfl⟩ := p.initial _ hy
  exact ⟨z,hz,(p.membership _ _).mp ay,p.transfer_stage n cert (mem_height.mp hz).2 hit⟩

end AmbientPair
end Cardinals.Triples
end
