module

public import Cardinals.Triples.SequenceStrong
public import Cardinals.Triples.SequenceReflectionMahlo

/-! Unbounded diagonal iteration with unrestricted club quantification. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct
open Iteration

set_option maxHeartbeats 2000000

variable {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭]

def StrongSuccess (κ : W) :=
  StrongThrough κ κ ∧ (∀ a ∈ κ, ∃ y ∈ κ, a ∈ y ∧ StrongThrough y y) ∧
    ∀ D : W, Club κ D → ∀ a ∈ κ, ∃ y ∈ D, a ∈ y ∧ StrongThrough y y

def strongSuccessDef : SetTheorySemisentence 1 :=
  “k. !strongThroughDef k k ∧
    (∀ a ∈ k, ∃ y ∈ k, a ∈ y ∧ !strongThroughDef y y) ∧
    ∀ D, !Club.dfn k D → ∀ a ∈ k, ∃ y ∈ D, a ∈ y ∧ !strongThroughDef y y”

@[simp] theorem strongSuccess_iff (κ : W) :
    (W ⊧/![κ] strongSuccessDef) ↔ StrongSuccess κ := by
  simp [strongSuccessDef,StrongSuccess]

/-- There are unboundedly many strongly inaccessible κ satisfying the
iteration through κ and reflecting the diagonal to every club. -/
def strongAssertion : SetTheorySentence :=
  ∀¹ (“a. !IsOrdinal.dfn a → ∃ k, a ∈ k ∧ !strongSuccessDef k” : SetTheorySemisentence 1)

theorem strongAssertion_iff :
    (W↓[ℒₛₑₜ] ⊧ strongAssertion) ↔ ∀ a : W, IsOrdinal a → ∃ κ : W, a ∈ κ ∧ StrongSuccess κ := by
  simp [strongAssertion]

theorem StrongSuccess.mahlo {κ : W} (h : StrongSuccess κ) : Mahlo κ := by
  refine ⟨h.1.inaccessible,?_⟩
  intro D club a ha
  obtain ⟨y,hy,ay,r⟩ := h.2.2 D club a ha
  exact ⟨y,hy,ay,r.inaccessible⟩

end Cardinals.Triples.Construct
end
