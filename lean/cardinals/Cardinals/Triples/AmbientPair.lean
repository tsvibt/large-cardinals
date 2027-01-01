module

public import Cardinals.Triples.AmbientOrdinals
public import Cardinals.Triples.ExtensionLower

/-! An elementary pair inside a third structure with indiscernible domains. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples

set_option maxHeartbeats 3200000

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- W is represented in V as the transitive set D. Inside W the set w
represents U. Indiscernibility compares i(w) with D in the full V. -/
structure AmbientPair {U W : Type} [SetStructure U] [SetStructure W]
    (j : U → W) (i : W → V) (w : W) (D : V) : Prop where
  pair : CodedPair j w
  injective : Function.Injective i
  membership : ∀ u v, i u ∈ i v ↔ u ∈ v
  code : ∀ v, v ∈ D ↔ ∃ u, i u = v
  regions : TwinRegions (i w) D

/-- The ambient model needs Zermelo only. The first two models satisfy ZF. -/
def AmbientConsequence (σ : SetTheorySentence) : Prop :=
  ∀ (U W Q : Type) [SetStructure U] [SetStructure W] [SetStructure Q]
    [Nonempty U] [Nonempty W] [Nonempty Q]
    [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Q↓[ℒₛₑₜ] ⊧* 𝗭]
    (j : U → W) (i : W → Q) (w : W) (D : Q),
    AmbientPair j i w D → W↓[ℒₛₑₜ] ⊧ σ

end Cardinals.Triples
end
