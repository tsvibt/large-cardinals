module

public import Cardinals.Triples.ConstructSelection
public import Cardinals.Triples.ConstructWorldChoice
public import Cardinals.Triples.SequenceReflectionCatalogue
public import Cardinals.Triples.SequenceReflectionLower

/-! A single parameter-free enumeration. The same formula is used in
the two ZF regions and in the surrounding model of Zermelo theory. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

set_option maxHeartbeats 3500000

def operations : List Operation :=
  basicOps ++ permOps ++ filterOps ++ [idOp,subOp,choiceOp]

abbrev Inner (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :=
  World (Member (V := V) operations)

def enumeration : SetTheorySemisentence 2 := Catalogue.step (program operations)

theorem uniform_enumeration : UniformStep enumeration where
  functional _ _ _ _ := Catalogue.functional (deterministic operations)
  forward p := Catalogue.step_forward p (deterministic operations) (deterministic operations)
    (preserved p operations)

theorem adequate (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    Adequate V operations where
  basic o t := by simp only [operations,List.mem_append]; exact .inl (.inl (.inl t))
  perm o t := by simp only [operations,List.mem_append]; exact .inl (.inl (.inr t))
  ident := by simp [operations]
  tests o t := by simp only [operations,List.mem_append]; exact .inl (.inr t)
  preserve o t := by
    simp only [operations,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with ((t | t) | t) | rfl | rfl | rfl
    · intro _ df dbl _ _ _ x y z e
      exact hered_basicOps df dbl x y z t e
    · intro _ df dbl _ _ _ x y z e
      exact hered_permOps df dbl x y z t e
    · intro _ df dbl _ _ _ x y z e
      exact hered_filterOps df dbl x y z t e
    · intro _ df dbl _ _ _ x y z e
      exact hered_idOp df dbl x y z e
    · exact subOp_preserves
    exact choiceOp_preserves

theorem inner_class (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    InnerClub (Member (V := V) operations) :=
  (adequate V).toClosedList.innerClub

end Cardinals.Triples.Construct
end
