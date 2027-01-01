module

public import Cardinals.Triples.InnerModel

/-!
# Absoluteness of the numerical row and ordered pairs
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

namespace Profile.Bottom.Interior

open FFL.FirstOrder.SetTheory Cardinals.Omega
variable {P : V → Prop} (K : Interior P s a d b)
variable [K.Sets↓[ℒₛₑₜ] ⊧* 𝗭] [K.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭]
local notation "Outer" => K.system.world.Sets

theorem val_zero : (0 : K.Sets).val = (0 : Outer) := by
  apply SetTheory.mem_ext_iff.mpr
  intro t
  refine iff_of_false (fun h => ?_) (by simp [SetTheory.zero_def])
  exact SetTheory.not_mem_empty (V := K.Sets) (x := (⟨t,K.transitive (0 : K.Sets).property h⟩ : K.Sets)) h

theorem val_succ (x : K.Sets) : (SetTheory.succ x).val = SetTheory.succ x.val := by
  apply SetTheory.mem_ext_iff.mpr
  intro t
  rw [mem_succ_iff]
  constructor
  · intro h
    let u : K.Sets := ⟨t,K.transitive (SetTheory.succ x).property h⟩
    rcases mem_succ_iff.mp (show u ∈ SetTheory.succ x from h) with e|m
    · exact .inl (congrArg Subtype.val e)
    exact .inr m
  rintro (rfl|m)
  · exact mem_succ_self x
  exact (mem_succ_iff (V := K.Sets)).mpr (Or.inr (show (⟨t,K.transitive x.property m⟩ : K.Sets) ∈ x from m))

theorem val_omega : (ω : K.Sets).val = (ω : Outer) := by
  apply SetTheory.mem_ext_iff.mpr
  intro t
  constructor
  · intro h
    rw [← K.system.omega_eq]
    exact ((closed_iff _).mp K.infinity).ω_subset
      ⟨t,K.transitive (ω : K.Sets).property h⟩ h
  have ind : IsInductive (ω : K.Sets).val := by
    constructor
    · rw [← SetTheory.zero_def,← K.val_zero]
      exact empty_mem_ω (V := K.Sets)
    intro x hx
    let y : K.Sets := ⟨x,K.transitive (ω : K.Sets).property hx⟩
    change SetTheory.succ y.val ∈ _
    rw [← K.val_succ]
    exact ω_succ_closed (show y ∈ (ω : K.Sets) from hx)
  exact ind.ω_subset t

theorem numeric (x : K.Sets) : x.val ∈ (ω : Outer) ↔ x ∈ (ω : K.Sets) := by
  rw [← K.val_omega]
  exact Iff.rfl

theorem val_doubleton (x y : K.Sets) : (doubleton x y).val = doubleton x.val y.val := by
  apply SetTheory.mem_ext_iff.mpr
  intro t
  rw [mem_doubleton_iff]
  constructor
  · intro h
    let u : K.Sets := ⟨t,K.transitive (doubleton x y).property h⟩
    exact (mem_doubleton_iff.mp (show u ∈ doubleton x y from h)).imp
      (congrArg Subtype.val) (congrArg Subtype.val)
  rintro (rfl|rfl)
  · exact (show x ∈ doubleton x y by simp)
  exact (show y ∈ doubleton x y by simp)

theorem val_pair (x y : K.Sets) : (kpair x y).val = kpair x.val y.val := by
  unfold kpair
  simp only [pair_eq_doubleton]
  simp only [SetTheory.singleton_def,K.val_doubleton]

end Profile.Bottom.Interior

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
