module

public import Cardinals.Triples.SequenceStrongInner
public import Cardinals.Triples.SequenceReflectionCatalogue

/-! Diagonal iteration in the transitive class of listed sets. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
  {ops : List Operation} (h : ClosedList V ops)

local notation "𝒲" => World (Member (V := V) ops)

include h in
theorem ClosedList.models_strong [𝒲↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    (ok : V↓[ℒₛₑₜ] ⊧ SequenceReflection.assertion (Catalogue.step (program ops))) :
    𝒲↓[ℒₛₑₜ] ⊧ strongAssertion :=
  h.innerClub.models_strong (Catalogue.listed_def _) (Catalogue.functional (deterministic ops))
    (fun _ hx => hx) ok

theorem mahlo_of_strong {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭]
    (ok : W↓[ℒₛₑₜ] ⊧ strongAssertion) : W↓[ℒₛₑₜ] ⊧ mahloAssertion := by
  apply mahloAssertion_iff.mpr
  intro a oa
  obtain ⟨κ,ak,hit⟩ := strongAssertion_iff.mp ok a oa
  exact ⟨κ,ak,hit.mahlo⟩

end Cardinals.Triples.Construct
end
