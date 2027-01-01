module

public import Cardinals.Triples.SequenceReflectionMahlo

/-! Arbitrarily large Mahlo cardinals in any certified transitive inner model. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct
open Iteration

set_option maxHeartbeats 2000000

def mahloAssertion : SetTheorySentence :=
  ∀¹ (“a. !IsOrdinal.dfn a → ∃ k, a ∈ k ∧ !mahloDef k” : SetTheorySemisentence 1)

theorem mahloAssertion_iff {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] :
    (W↓[ℒₛₑₜ] ⊧ mahloAssertion) ↔ ∀ a : W, IsOrdinal a → ∃ κ : W, a ∈ κ ∧ Mahlo κ := by
  simp [mahloAssertion]

namespace InnerClub

variable {V : Type} [SetStructure V] {C : V → Prop} (c : InnerClub C)

open OrdinalRun SequenceReflection
variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
  [Nonempty (World C)] [(World C)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {σ : SetTheorySemisentence 2} (h : Functional V σ)
  (values : ∀ x : V, C x → ∃ b : V, At σ b x)

include c h values

theorem mahlo_of_success {κ : World C} (ok : V ⊧/![κ.val] (success σ)) :
    Mahlo κ := by
  obtain ⟨_,hit,_,diag⟩ := (success_iff h _).mp ok
  exact c.mahlo (fun _ hx => (h.certified_iff _).mpr (values _ hx)) hit
    (fun _ ht => diag _ ((h.certified_iff _).mp ht))

theorem unbounded_mahlo (ok : V↓[ℒₛₑₜ] ⊧ assertion σ) :
    ∀ a : World C, IsOrdinal a → ∃ κ : World C, a ∈ κ ∧ Mahlo κ := by
  intro a oa
  obtain ⟨k,ak,y⟩ := (above_iff σ _).mp ((assertion_iff σ).mp ok a.val) ((c.ordinal_iff _).mpr oa)
  obtain ⟨_,⟨R,p,s⟩,_⟩ := (success_iff h _).mp y
  exact ⟨⟨k,c.ord _ (s _ _ p).1.1⟩,ak,c.mahlo_of_success h values y⟩

/-- The conclusion is a single sentence in the language of membership
with the inner model's own powers, functions and clubs. -/
theorem models_mahlo (ok : V↓[ℒₛₑₜ] ⊧ assertion σ) : (World C)↓[ℒₛₑₜ] ⊧ mahloAssertion :=
  mahloAssertion_iff.mpr (c.unbounded_mahlo h values ok)

end InnerClub
end Cardinals.Triples.Construct
end
