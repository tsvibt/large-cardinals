module

public import Cardinals.Triples.SecondTransfer
public import Cardinals.Triples.SequenceReflectionLower

/-! An explicit sentence for the iterated club tests along an ordinal recursion. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples

set_option maxHeartbeats 3200000

open OrdinalRun TwinRegions Iteration

namespace SecondReflection
open SequenceReflection (through cert cert_iff size size_at forall_formula)

def liftThrough (σ : SetTheorySemisentence 2) : SetTheorySemisentence 2 :=
  Iteration.throughDef (SequenceReflection.through σ) (cert σ)

def success (σ : SetTheorySemisentence 2) : SetTheorySemisentence 1 :=
  “k. !size k ∧ !(liftThrough σ) k k ∧
    (∀ a ∈ k, ∃ y ∈ k, a ∈ y ∧ !(liftThrough σ) y y) ∧
    ∀ C, !(cert σ) C → !Club.dfn k C →
      ∀ a ∈ k, ∃ y ∈ C, a ∈ y ∧ !(liftThrough σ) y y”

def above (σ : SetTheorySemisentence 2) : SetTheorySemisentence 1 :=
  “a. !IsOrdinal.dfn a → ∃ k, a ∈ k ∧ !(success σ) k”

/-- There are arbitrarily large such cardinals. The formula is computed
from σ alone without choosing a model or a proof of uniformity. -/
def assertion (σ : SetTheorySemisentence 2) : SetTheorySentence := ∀¹ (above σ)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
  {σ : SetTheorySemisentence 2} (h : Functional V σ)

theorem liftThrough_iff (κ α : V) :
    (V ⊧/![κ,α] (liftThrough σ)) ↔ Second h.sequenceOrder.order κ α :=
  Iteration.through_iff _ _ κ α

theorem success_iff (κ : V) :
    (V ⊧/![κ] (success σ)) ↔ (V ⊧/![κ] size) ∧ Second h.sequenceOrder.order κ κ ∧
      (∀ a ∈ κ, ∃ y ∈ κ, a ∈ y ∧ Second h.sequenceOrder.order y y) ∧
      ∀ C : V, (∃ b : V, At σ b C) → Club κ C →
        ∀ a ∈ κ, ∃ y ∈ C, a ∈ y ∧ Second h.sequenceOrder.order y y := by
  simp [success,liftThrough_iff h,cert_iff]


omit [V↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem assertion_iff (σ : SetTheorySemisentence 2) :
    (V↓[ℒₛₑₜ] ⊧ assertion σ) ↔ ∀ x : V, V ⊧/![x] (above σ) :=
  forall_formula (above σ)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem above_iff (σ : SetTheorySemisentence 2) (x : V) :
    (V ⊧/![x] (above σ)) ↔ (IsOrdinal x → ∃ κ : V, x ∈ κ ∧ V ⊧/![κ] (success σ)) := by
  simp [above]

variable {U W Q : Type} [SetStructure U] [SetStructure W] [SetStructure Q]
  [Nonempty U] [Nonempty W] [Nonempty Q]
  [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Q↓[ℒₛₑₜ] ⊧* 𝗭]
  {j : U → W} {i : W → Q} {w : W} {D : Q}

variable {σ : SetTheorySemisentence 2}

theorem success_at (h : UniformStep σ) (a : AmbientPair j i w D) :
    W ⊧/![height w] (success σ) := by
  have hW := h.functional W
  have c := a.transfer_certified hW (h.functional Q) (h.forward a)
  exact (success_iff hW _).mpr ⟨size_at a.pair,a.second_height c,a.unbounded_second c,
    fun _ hit => a.club_second c ((hW.certified_iff _).mpr hit)⟩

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

end SecondReflection

end Cardinals.Triples
end
