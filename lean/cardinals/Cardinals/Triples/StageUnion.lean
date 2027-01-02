module

public import Cardinals.Triples.StageInternal

/-! The external union and a reduction of each of its proofs to one level. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples
open Construct
set_option maxHeartbeats 3000000

def stageUnion : SetTheory := 𝗭𝗙𝗖 ∪ Set.range stageAssertion

theorem stageUnion_satisfiable_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    Satisfiable stageUnion := by
  obtain ⟨M,S,N,Z,h⟩ := all_stages_model_of_triples f
  apply satisfiable_intro M
  apply models_theory_iff.mpr
  rintro σ (base | ⟨i,rfl⟩)
  · exact models_theory_iff.mp Z σ base
  exact (stageAssertion_iff i).mpr (h i)

namespace StageUnion

theorem descent {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
    {i n : ℕ} (le : i ≤ n) (h : V↓[ℒₛₑₜ] ⊧ stageAssertion n) :
    V↓[ℒₛₑₜ] ⊧ stageAssertion i := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih (previous_assertion _ h)

def bounded (n : ℕ) : SetTheory :=
  𝗭𝗙𝗖 ∪ {σ | ∃ i ≤ n, stageAssertion i = σ}

theorem cover {s : SetTheory} (fin : Set.Finite s) (sub : s ⊆ stageUnion) :
    ∃ n, s ⊆ bounded n := by
  induction s, fin using Set.Finite.induction_on with
  | empty => exact ⟨0,Set.empty_subset _⟩
  | @insert σ s _ _ ih =>
    obtain ⟨n,hn⟩ := ih (fun _ h => sub (.inr h))
    rcases sub (Set.mem_insert σ s) with base | ⟨i,rfl⟩
    · exact ⟨n,Set.insert_subset (.inl base) hn⟩
    refine ⟨max i n,Set.insert_subset (.inr ⟨i,le_max_left _ _,rfl⟩) ?_⟩
    intro τ ht
    rcases hn ht with b | ⟨j,hj,rfl⟩
    · exact .inl b
    exact .inr ⟨j,hj.trans (le_max_right _ _),rfl⟩

theorem models_bounded {V : Type} [SetStructure V] [Nonempty V] {n : ℕ}
    (h : V↓[ℒₛₑₜ] ⊧* stageTheory n) : V↓[ℒₛₑₜ] ⊧* bounded n := by
  obtain ⟨top,zfc⟩ := Semantics.ModelsSet.insert_iff.mp h
  have : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 := zfc
  apply models_theory_iff.mpr
  rintro σ (base | ⟨i,le,rfl⟩)
  · exact models_theory_iff.mp zfc σ base
  exact descent le top

theorem reduce {φ : SetTheorySentence} (pr : stageUnion ⊢ φ) :
    ∃ n, stageTheory n ⊢ φ := by
  obtain ⟨s,sub,fin,der⟩ := Entailment.Compact.finite_provable pr
  obtain ⟨n,le⟩ := cover ((Set.adjunctiveSet_finite_iff s).mp fin) sub
  have z : 𝗭𝗙 ⊆ stageTheory n := fun _ h => .inr (.inl h)
  let : 𝗘𝗤 ℒₛₑₜ ⪯ stageTheory n := Entailment.weakerThan_iff.mpr fun h =>
    Entailment.Axiomatized.weakening z (Entailment.WeakerThan.pbl h)
  refine ⟨n,?_⟩
  apply SetTheory.complete.{0}
  intro V _ _ model
  exact models_of_provable (Semantics.ModelsSet.of_subset (models_bounded model) le) der

end StageUnion

theorem stageUnion_reflection_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ArithmeticReflection stageUnion := by
  intro σ hs pr
  obtain ⟨n,der⟩ := StageUnion.reduce pr
  exact stage_reflection_of_triples n f σ hs der

end Cardinals.Triples
end
