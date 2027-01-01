module

public import Cardinals.Triples.AssignmentStandard
public import Cardinals.Triples.AssignmentSchemes
public import Cardinals.Triples.ZFCInstances

/-!
# Semantic inputs for the internal ZFC test

It suffices to check the fixed axioms in the presented structure and
the two semantic closure conditions for internally coded predicates.
In particular one can then derive the ordinary ZFC model instance.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Reflection SetTheory
open scoped FFL.FirstOrder.Bounding

namespace Names

structure Schemes (D : Names M) (A : Logic ℒₛₑₜ M) (R : M → M → M → Prop) : Prop where
  separate : ∀ t, IsSemiformula ℒₛₑₜ 1 t → ∀ u, D.Separates A R t u
  range : ∀ t, IsSemiformula ℒₛₑₜ 2 t → ∀ u, D.Functional A R t u → D.HasRange A R t u

namespace Presents
variable {D : Names M} {A : Logic ℒₛₑₜ M} {R : M → M → M → Prop}
    {V : Type*} [SetStructure V] (s : D.Presents R V) (a : D.Reads A R)
    [Nonempty V] (basic : V↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧) (choice : V↓[ℒₛₑₜ] ⊧ Axiom.choice)
    (sch : D.Schemes A R)

include s a basic choice sch

theorem valid_zfc {p : M} (hp : p ∈ (𝗭𝗙𝗖).axiomClass) : ∀ e, A.sat e p := by
  rcases (zfc_iff p).mp hp with ⟨σ,b,rfl⟩ | rfl | ⟨t,ht,hc⟩ | ⟨t,ht,hc⟩
  · exact fun e => (s.sentence a σ e).mpr (models_theory_iff.mp basic σ b)
  · exact fun e => (s.sentence a _ e).mpr choice
  · exact (a.separation ht hc).mpr (sch.separate t ht)
  · exact (a.replacement ht hc).mpr (sch.range t ht)

theorem model : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 := by
  refine models_theory_iff.mpr fun σ h => (s.sentence a σ 0).mp ?_
  exact s.valid_zfc a basic choice sch (Theory.quote_mem_axiomClass h) 0

end Presents
end Names

end Cardinals.Triples.Selection
end
