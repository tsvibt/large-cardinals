module

public import Cardinals.Triples.DiagonalTower
public import Cardinals.Triples.SequenceReflectionLower

/-! An explicit sentence for the iterated club tests along an ordinal recursion. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples

set_option maxHeartbeats 3200000

open OrdinalRun TwinRegions Iteration

namespace StageReflection
open SequenceReflection (through cert cert_iff size size_at forall_formula)

variable (level : ℕ)

def liftThrough (σ : SetTheorySemisentence 2) : SetTheorySemisentence 2 :=
  Iteration.test (SequenceReflection.through σ) (cert σ) level

def success (σ : SetTheorySemisentence 2) : SetTheorySemisentence 1 :=
  “k. !size k ∧ !(liftThrough level σ) k k ∧
    (∀ a ∈ k, ∃ y ∈ k, a ∈ y ∧ !(liftThrough level σ) y y) ∧
    ∀ C, !(cert σ) C → !Club.dfn k C →
      ∀ a ∈ k, ∃ y ∈ C, a ∈ y ∧ !(liftThrough level σ) y y”

def above (σ : SetTheorySemisentence 2) : SetTheorySemisentence 1 :=
  “a. !IsOrdinal.dfn a → ∃ k, a ∈ k ∧ !(success level σ) k”

/-- There are arbitrarily large such cardinals. The formula is computed
from the external level and σ without choosing a model or a proof of uniformity. -/
def assertion (σ : SetTheorySemisentence 2) : SetTheorySentence := ∀¹ (above level σ)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
  {σ : SetTheorySemisentence 2} (h : Functional V σ)

theorem liftThrough_iff (κ α : V) :
    (V ⊧/![κ,α] (liftThrough level σ)) ↔ CertifiedStage h.sequenceOrder.order level κ α :=
  Iff.rfl

theorem success_iff (κ : V) :
    (V ⊧/![κ] (success level σ)) ↔ (V ⊧/![κ] size) ∧ CertifiedStage h.sequenceOrder.order level κ κ ∧
      (∀ a ∈ κ, ∃ y ∈ κ, a ∈ y ∧ CertifiedStage h.sequenceOrder.order level y y) ∧
      ∀ C : V, (∃ b : V, At σ b C) → Club κ C →
        ∀ a ∈ κ, ∃ y ∈ C, a ∈ y ∧ CertifiedStage h.sequenceOrder.order level y y := by
  simp [success,liftThrough_iff level h,cert_iff]


omit [V↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem assertion_iff (σ : SetTheorySemisentence 2) :
    (V↓[ℒₛₑₜ] ⊧ assertion level σ) ↔ ∀ x : V, V ⊧/![x] (above level σ) :=
  forall_formula (above level σ)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem above_iff (σ : SetTheorySemisentence 2) (x : V) :
    (V ⊧/![x] (above level σ)) ↔ (IsOrdinal x → ∃ κ : V, x ∈ κ ∧ V ⊧/![κ] (success level σ)) := by
  simp [above]

variable {U W Q : Type} [SetStructure U] [SetStructure W] [SetStructure Q]
  [Nonempty U] [Nonempty W] [Nonempty Q]
  [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Q↓[ℒₛₑₜ] ⊧* 𝗭]
  {j : U → W} {i : W → Q} {w : W} {D : Q}

variable {σ : SetTheorySemisentence 2}

theorem success_at (h : UniformStep σ) (a : AmbientPair j i w D) :
    W ⊧/![height w] (success level σ) := by
  have hW := h.functional W
  have c := a.transfer_certified hW (h.functional Q) (h.forward a)
  exact (success_iff level hW _).mpr ⟨size_at a.pair,a.stage_height level c,a.stage_unbounded level c,
    fun _ hit => a.stage_club level c ((hW.certified_iff _).mpr hit)⟩

/-- First transfer the witness down for each parameter from U. Then
transfer the resulting sentence back up with no parameter. -/
theorem consequence (h : UniformStep σ) : AmbientConsequence (assertion level σ) := by
  intro U W Q _ _ _ _ _ _ _ _ _ j i w D a
  have eq : (U↓[ℒₛₑₜ] ⊧ assertion level σ) ↔ (W↓[ℒₛₑₜ] ⊧ assertion level σ) := by
    simpa [Matrix.empty_eq] using a.pair.elementary (assertion level σ) ![]
  apply eq.mp
  apply (assertion_iff level σ).mpr
  intro x
  have step : (U ⊧/![x] (above level σ)) ↔ (W ⊧/![j x] (above level σ)) := by
    simpa only [Function.comp_def, Matrix.comp_vecCons', Matrix.empty_eq] using
      a.pair.elementary (above level σ) ![x]
  refine step.mpr ((above_iff level _ _).mpr fun o => ⟨height w,?_,success_at level h a⟩)
  exact mem_height.mpr ⟨(a.pair.code _).mpr ⟨x,rfl⟩,o⟩

end StageReflection

end Cardinals.Triples
end
