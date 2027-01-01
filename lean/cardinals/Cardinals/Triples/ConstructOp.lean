module

public import Cardinals.Triples.RunAbsolute

/-! A binary operation with a parameter-free graph absolute along the ambient inclusion. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

set_option maxHeartbeats 2500000

structure Operation where
  form : SetTheorySemisentence 3
  total : ∀ {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] (x y : V),
    ∃! z, V ⊧/![x,y,z] form
  move : ∀ {U W Q : Type} [SetStructure U] [SetStructure W] [SetStructure Q]
    [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] [Nonempty Q] [Q↓[ℒₛₑₜ] ⊧* 𝗭]
    {j : U → W} {i : W → Q} {w : W} {D : Q},
    AmbientPair j i w D → ∀ x y z, (W ⊧/![x,y,z] form) → Q ⊧/![i x,i y,i z] form

end Cardinals.Triples.Construct
end
