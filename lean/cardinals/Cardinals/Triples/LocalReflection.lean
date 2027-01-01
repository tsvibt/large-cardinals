module

public import Cardinals.Triples.ConcreteReflection
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.D2

/-!
# Reflection for the direct translation, inside IΣ₁

The equivalence of the two provability tests at each quoted prenex input is
itself provable in IΣ₁. The input sentence is standard, but an alleged proof
of it can have arbitrary internal length.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Cardinals.Triples.Reflection
open Cardinals.Omega

section
variable {T : SetTheory} [T.Presentation 𝚺 1]
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem proofTest_at (base : 𝗭 ⊆ T) (p : Prenex) :
    Holds (proofTest T) (code p.val : V) ↔
      Provable T (⌜translation.translate p.val⌝ : V) := by
  rw [proofTest_iff, application_quote]
  have h := Entailment.Axiomatized.weakening base (translates p)
  exact ⟨modus_ponens_sentence T (internalize_provability (Entailment.mdp Entailment.and₁ h)),
    modus_ponens_sentence T (internalize_provability (Entailment.mdp Entailment.and₂ h))⟩

theorem tests_equivalent (base : 𝗭 ⊆ T) (p : Prenex) :
    𝗜𝚺₁ ⊢ (proofTest T).val/[↑(code p.val)] 🡘
      provabilityPred T (translation.translate p.val) := by
  apply Arithmetic.complete.{0}
  intro M _ _
  simpa [models_iff, Holds] using proofTest_at (V := M) base p

theorem direct_local (base : 𝗭 ⊆ T)
    {σ : ArithmeticSentence} (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) :
    𝗜𝚺₁ ⊢ sentence syntaxTests (proofTest T) 🡒
      provabilityPred T (translation.translate σ) 🡒 σ := by
  have he : 𝗜𝚺₁ ⊢ σ 🡘 hσ.prenex.val := by simpa using hσ.provable_prenex 𝗜𝚺₁
  have forward : 𝗣𝗔 ⊢ σ 🡒 hσ.prenex.val :=
    Entailment.WeakerThan.pbl (Entailment.mdp Entailment.and₁ he)
  have tr : T ⊢ translation.translate σ 🡒 translation.translate hσ.prenex.val :=
    Entailment.Axiomatized.weakening base (by simpa using Omega.transfer_z forward)
  apply Arithmetic.complete.{0}
  intro M _ _
  apply Semantics.Imp.models_imply.mpr
  intro r
  apply Semantics.Imp.models_imply.mpr
  intro d
  have hp : Provable T (⌜translation.translate σ⌝ : M) := by simpa using d
  have hn := modus_ponens_sentence T (internalize_provability tr) hp
  have hi := (proofTest_at base hσ.prenex).mpr hn
  exact Semantics.Imp.models_imply.mp
    (models_of_provable inferInstance (Entailment.mdp Entailment.and₂ he))
    (quoted (syntax_quotes M) r hσ.prenex hi)

end

theorem rfn_direct {σ : ArithmeticSentence} (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) :
    𝗜𝚺₁ ⊢ rfn 🡒 provabilityPred Iteration.theory (translation.translate σ) 🡒 σ :=
  direct_local (Set.Subset.trans z_subset_zfc Set.subset_union_left) hσ

/-- Consistency of the full theory, using its ordinary coded proofs. -/
theorem rfn_con : 𝗜𝚺₁ ⊢ rfn 🡒 ∼provabilityPred Iteration.theory ⊥ := by
  have h := rfn_direct (σ := ⊥) (by simp)
  apply Arithmetic.complete.{0}
  intro M _ _
  have a := models_of_provable (M := M) inferInstance h
  simpa [models_iff] using a

end Cardinals.Triples.Reflection
end
