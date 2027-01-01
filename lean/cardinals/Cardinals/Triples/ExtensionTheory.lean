module

public import Cardinals.Triples.InnerPair
public import Cardinals.Triples.InnerLower

/-!
# Finite extensions of ZF and their arithmetic reflection sentences
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection
open FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Cardinals.Triples
open Reflection

/-- A proper elementary pair with transitive, subset-closed range
represented by w in the target. -/
structure CodedPair {U W : Type} [SetStructure U] [SetStructure W] (j : U → W) (w : W) : Prop where
  elementary : Elementary j
  transitive : ∀ u v, v ∈ j u → ∃ z, j z = v
  subsets : ∀ u v, v ⊆ j u → ∃ z, j z = v
  code : ∀ v, v ∈ w ↔ ∃ u, j u = v
  proper : ¬∃ u, j u = w

/-- A sentence true in the target of every coded ZF pair. -/
def PairConsequence (σ : SetTheorySentence) : Prop :=
  ∀ (U W : Type) [SetStructure U] [SetStructure W] [Nonempty U] [Nonempty W]
    [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (j : U → W) (w : W),
    CodedPair j w → W↓[ℒₛₑₜ] ⊧ σ

def extendZF (S : Finset SetTheorySentence) : SetTheory := 𝗭𝗙 ∪ (S : SetTheory)

variable (S : Finset SetTheorySentence)

instance extendPresentation : (extendZF S).Presentation 𝚺 1 :=
  Theory.Presentation.add fraenkel (Theory.Presentation.ofFinite _ S.finite_toSet)

theorem extend_axioms {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (p : V) :
    p ∈ (extendZF S).axiomClass ↔ p ∈ (𝗭𝗙).axiomClass ∨ ∃ σ ∈ S, p = ⌜σ⌝ := by
  let := Theory.Presentation.ofFinite _ S.finite_toSet
  exact (Theory.mem_axiomClass_union (T := 𝗭𝗙) (U := (S : SetTheory))).trans
    (or_congr Iff.rfl (Reflection.finite_iff _ S.finite_toSet p))

theorem extend_base : 𝗭 ⊆ extendZF S :=
  Set.Subset.trans (show 𝗭 ⊆ 𝗭𝗙 from Set.subset_union_left) Set.subset_union_left

def extensionReflection := sentence syntaxTests (proofTest (extendZF S))

theorem extensionReflection_iff :
    (ℕ↓[ℒₒᵣ] ⊧ extensionReflection S) ↔ ArithmeticReflection (extendZF S) :=
  reflection_iff (extend_base S)

theorem extensionReflection_piTwo : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 2 (extensionReflection S) :=
  piTwo _ _

theorem extension_consistency :
    𝗜𝚺₁ ⊢ extensionReflection S 🡒 ∼provabilityPred (extendZF S) ⊥ :=
  consistency (extend_base S)

end Cardinals.Triples
end
