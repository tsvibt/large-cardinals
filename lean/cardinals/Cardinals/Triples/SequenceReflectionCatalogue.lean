module

public import Cardinals.Triples.SequenceReflectionInner
public import Cardinals.Triples.ConstructWorldBST

/-! Interpret the sequence sentence in the transitive catalogue of a closed list. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
  {ops : List Operation} (h : ClosedList V ops)

include h

theorem ClosedList.innerClub : InnerClub (Member (V := V) ops) where
  down := down h
  ord _ := ordinal ops

local notation "𝒲" => World (Member (V := V) ops)

theorem ClosedList.models_mahlo [𝒲↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    (ok : V↓[ℒₛₑₜ] ⊧ SequenceReflection.assertion (Catalogue.step (program ops))) :
    𝒲↓[ℒₛₑₜ] ⊧ mahloAssertion :=
  h.innerClub.models_mahlo (Catalogue.functional (deterministic ops)) (fun _ hx => hx) ok

end Cardinals.Triples.Construct
end
