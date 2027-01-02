module

public import Cardinals.Triples.ConstructStrong
public import Cardinals.Triples.StageInner

/-! Arithmetic soundness for the diagonal iteration with all internal clubs. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples
open Construct
set_option maxHeartbeats 3000000

variable (level : ℕ)

def stageTheory : SetTheory := insert (stageAssertion level) 𝗭𝗙𝗖

def stagePremise : SetTheorySentence := StageReflection.assertion level enumeration

theorem stage_interpreted (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (ok : V↓[ℒₛₑₜ] ⊧ stagePremise level) : (Inner V)↓[ℒₛₑₜ] ⊧* stageTheory level := by
  have := inner_zfc V
  exact Semantics.ModelsSet.insert_iff.mpr ⟨(adequate V).toClosedList.models_stage level ok,this⟩

theorem stage_satisfiable_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    Satisfiable (stageTheory level) :=
  by
    obtain ⟨U,W,Q,_,_,_,_,_,_,_,_,_,j,i,w,D,a⟩ := ambient_pair_of_triples f
    exact satisfiable_intro (Inner W) (stage_interpreted level W
      (StageReflection.consequence level uniform_enumeration U W Q j i w D a))

/-- One pair, hence one inner model, works simultaneously for every
external level. The witnesses above a bound may depend on the level. -/
theorem all_stages_model_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ∃ (M : Type) (_ : SetStructure M) (_ : Nonempty M) (_ : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖),
      ∀ level : ℕ, ∀ a : M, IsOrdinal a → ∃ κ : M, a ∈ κ ∧ Stage level κ κ ∧
        (∀ i ∈ κ, ∃ y ∈ κ, i ∈ y ∧ Stage level y y) ∧
        ∀ C : M, Iteration.Club κ C → ∀ i ∈ κ, ∃ y ∈ C, i ∈ y ∧ Stage level y y := by
  obtain ⟨U,W,Q,_,_,_,_,_,_,_,_,_,j,i,w,D,a⟩ := ambient_pair_of_triples f
  have := inner_zfc W
  have p (level : ℕ) := StageReflection.consequence level uniform_enumeration U W Q j i w D a
  exact ⟨Inner W,inferInstance,inferInstance,this,fun level =>
    (stageAssertion_iff level).mp ((adequate W).toClosedList.models_stage level (p level))⟩

/-- Expand the large cardinal conclusion in the inner model. -/
theorem stage_model_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ∃ (M : Type) (_ : SetStructure M) (_ : Nonempty M) (_ : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖),
      ∀ a : M, IsOrdinal a → ∃ κ : M, a ∈ κ ∧ Stage level κ κ ∧
        (∀ i ∈ κ, ∃ y ∈ κ, i ∈ y ∧ Stage level y y) ∧
        ∀ C : M, Iteration.Club κ C → ∀ i ∈ κ, ∃ y ∈ C, i ∈ y ∧ Stage level y y := by
  obtain ⟨M,S,N,Z,h⟩ := all_stages_model_of_triples f
  exact ⟨M,S,N,Z,h level⟩

end Cardinals.Triples
end
