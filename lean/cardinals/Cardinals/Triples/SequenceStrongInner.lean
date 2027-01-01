module

public import Cardinals.Triples.SequenceStrongTransfer
public import Cardinals.Triples.SequenceStrongAssertion

/-! Realize the diagonal iteration on a proper class of cardinals in the inner model. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct
open Iteration

set_option maxHeartbeats 2000000

namespace InnerClub

open OrdinalRun SequenceReflection

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
  {C : V → Prop} [Nonempty (World C)] [(World C)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  (c : InnerClub C) (defC : ℒₛₑₜ-predicate C)
  {σ : SetTheorySemisentence 2} (h : Functional V σ)
  (values : ∀ x : V, C x → ∃ b : V, At σ b x)

include c defC h values

theorem strong_of_success {κ : World C} (ok : V ⊧/![κ.val] (success σ)) :
    StrongSuccess κ := by
  have cert (x : V) (hx : C x) := (h.certified_iff _).mpr (values _ hx)
  obtain ⟨_,hit,unb,diag⟩ := (success_iff h _).mp ok
  refine ⟨c.strongDiagonal defC cert hit,?_,c.strongClub defC cert
    (fun _ ht => diag _ ((h.certified_iff _).mp ht))⟩
  intro a ha
  obtain ⟨y,hy,ay,t⟩ := unb a.val ha
  obtain ⟨z,hz,rfl⟩ := c.mem_val.mp hy
  exact ⟨z,hz,ay,c.strongDiagonal defC cert t⟩

theorem unbounded_strong (ok : V↓[ℒₛₑₜ] ⊧ assertion σ) :
    ∀ a : World C, IsOrdinal a → ∃ κ : World C, a ∈ κ ∧ StrongSuccess κ := by
  intro a oa
  obtain ⟨k,ak,y⟩ := (above_iff σ _).mp ((assertion_iff σ).mp ok a.val) ((c.ordinal_iff _).mpr oa)
  obtain ⟨_,⟨R,p,s⟩,_⟩ := (success_iff h _).mp y
  exact ⟨⟨k,c.ord _ (s _ _ p).1.1⟩,ak,c.strong_of_success defC h values y⟩

theorem models_strong (ok : V↓[ℒₛₑₜ] ⊧ assertion σ) :
    (World C)↓[ℒₛₑₜ] ⊧ strongAssertion :=
  strongAssertion_iff.mpr (c.unbounded_strong defC h values ok)

end InnerClub

end Cardinals.Triples.Construct
end
