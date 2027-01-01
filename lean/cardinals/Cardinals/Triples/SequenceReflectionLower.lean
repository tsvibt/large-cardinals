module

public import Cardinals.Triples.SequenceReflectionAmbient
public import Cardinals.Triples.AmbientLower

/-! Arithmetic reflection for ZF with the single sentence of iterated club tests. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples

set_option maxHeartbeats 3200000

open OrdinalRun TwinRegions Iteration

/-- A fixed step formula gives a fixed finite extension. The PA implication
quantifies over all internal proofs and arithmetic sentences. -/
theorem f_implies_sequence_reflection {σ : SetTheorySemisentence 2} (h : UniformStep σ) :
    𝗣𝗔 ⊢ F 🡒 extensionReflection {SequenceReflection.assertion σ} := by
  apply f_implies_ambient_reflection
  intro τ mem
  rw [Finset.mem_singleton.mp mem]
  exact SequenceReflection.consequence h

theorem sequence_reflection_of_triples {σ : SetTheorySemisentence 2} (h : UniformStep σ)
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ArithmeticReflection (extendZF {SequenceReflection.assertion σ}) := by
  refine ambient_reflection_of_triples _ ?_ f
  intro τ mem
  rw [Finset.mem_singleton.mp mem]
  exact SequenceReflection.consequence h

end Cardinals.Triples
end
