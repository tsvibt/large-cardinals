module

public import Cardinals.Triples.ConstructUniverse
public import Cardinals.Triples.ConstructWorldSchemes

/-! A transitive definable class containing all ordinals and satisfying
ZFC in an arbitrary, possibly ill-founded, first-order model of ZF. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct
set_option maxHeartbeats 3000000

variable (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem selection : HasSelection V operations :=
  fun {_} => select_sat (adequate V)

theorem inner_zfc : (Inner V)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 := by
  have h := (adequate V).toClosedList
  have b := world_bst h (by simp [operations])
  have s := world_sep (adequate V) (selection V)
  have r := world_repl (adequate V) (selection V)
  have c := world_ac h (by simp [operations])
  exact Semantics.ModelsSet.union_iff.mpr ⟨Semantics.ModelsSet.union_iff.mpr
    ⟨Semantics.ModelsSet.union_iff.mpr ⟨b,s⟩,r⟩,c⟩

def premise : SetTheorySentence := SequenceReflection.assertion enumeration

theorem inner_mahlo (ok : V↓[ℒₛₑₜ] ⊧ premise) :
    (Inner V)↓[ℒₛₑₜ] ⊧* insert mahloAssertion 𝗭𝗙𝗖 := by
  have := inner_zfc V
  exact Semantics.ModelsSet.insert_iff.mpr ⟨(adequate V).toClosedList.models_mahlo ok,this⟩

end Cardinals.Triples.Construct
end
