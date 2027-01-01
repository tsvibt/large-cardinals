module

public import Cardinals.Triples.SequenceReflection

/-! The smaller height satisfies the formula in the ZF universe. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples

set_option maxHeartbeats 3200000

open OrdinalRun TwinRegions Iteration

namespace SequenceReflection

variable {U W Q : Type} [SetStructure U] [SetStructure W] [SetStructure Q]
  [Nonempty U] [Nonempty W] [Nonempty Q]
  [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Q↓[ℒₛₑₜ] ⊧* 𝗭]
  {j : U → W} {i : W → Q} {w : W} {D : Q}

theorem size_iff (κ : W) :
    (W ⊧/![κ] size) ↔ Huge.UncountableCardinal κ ∧ Positive.Limit κ ∧
      ∀ X ∈ Height.level κ, ¬CardLE κ X ∧ ∀ g ∈ κ ^ X, range g ≠ κ := by
  simp [size]
  intro h _
  apply forall_congr'
  intro X
  have o := h.1
  have e : (∃ a ∈ κ, ∃ y, (W ⊧/![y,a] Height.stageDef) ∧ X ∈ y) ↔ X ∈ Height.level κ := by
    rw [Height.mem_level]
    refine exists_congr fun a => and_congr_right fun ha => ?_
    simp only [Height.eval_stageDef (IsOrdinal.of_mem ha),exists_eq_left]
  rw [← e]
  simp

omit [Nonempty U] [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem cut (a : CodedPair j w) : Height.Cut j (height w) where
  elementary := a.elementary
  transitive := a.transitive
  closed := a.subsets
  ordinals v := by rw [mem_height,a.code,and_comm]

theorem size_at (a : CodedPair j w) : W ⊧/![height w] size := by
  have c := cut a
  exact (size_iff _).mpr ⟨c.uncountable,c.limit,fun _ hx =>
    ⟨c.level_no_injection hx,c.level_no_surjection hx⟩⟩

variable {σ : SetTheorySemisentence 2}

theorem success_at (h : UniformStep σ) (a : AmbientPair j i w D) :
    W ⊧/![height w] (success σ) := by
  have hW := h.functional W
  have c := a.transfer_certified hW (h.functional Q) (h.forward a)
  exact (success_iff hW _).mpr ⟨size_at a.pair,a.through_height c,a.unbounded_diagonal c,
    fun _ hit => a.club_diagonal c ((hW.certified_iff _).mpr hit)⟩

/-- First transfer the witness down for each parameter from U. Then
transfer the resulting sentence back up with no parameter. -/
theorem consequence (h : UniformStep σ) : AmbientConsequence (assertion σ) := by
  intro U W Q _ _ _ _ _ _ _ _ _ j i w D a
  have eq : (U↓[ℒₛₑₜ] ⊧ assertion σ) ↔ (W↓[ℒₛₑₜ] ⊧ assertion σ) := by
    simpa [Matrix.empty_eq] using a.pair.elementary (assertion σ) ![]
  apply eq.mp
  apply (assertion_iff σ).mpr
  intro x
  have step : (U ⊧/![x] (above σ)) ↔ (W ⊧/![j x] (above σ)) := by
    simpa only [Function.comp_def, Matrix.comp_vecCons', Matrix.empty_eq] using
      a.pair.elementary (above σ) ![x]
  refine step.mpr ((above_iff _ _).mpr fun o => ⟨height w,?_,success_at h a⟩)
  exact mem_height.mpr ⟨(a.pair.code _).mpr ⟨x,rfl⟩,o⟩

end SequenceReflection

end Cardinals.Triples
end
