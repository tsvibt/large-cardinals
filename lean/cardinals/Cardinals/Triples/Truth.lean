module

public import Cardinals.Triples.Trials
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.General
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.FreeVariables

/-!
# Concrete syntax and truth for the lower bound

The numerical codes in Reflection are the Encodable codes. The equations below
connect them to Foundation's internal quotation, including in nonstandard models.
The reverse decoding is deliberately restricted to standard numbers.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Cardinals.Triples.Reflection

/-- The argument of `partialTrue` is one less than the hierarchy level. -/
def syntaxTests : Coding where
  isSentence := (isSentence ℒₒᵣ).sigma
  isPrenex := (isPrenexHierarchy 𝚺 1).sigma
  partialTrue := Bootstrapping.partialTrue 𝚺 0

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem closed_iff (x : V) :
    Holds syntaxTests.isSentence x ↔ (ℒₒᵣ).IsSentence x :=
  isSentence_sigma_iff (L := ℒₒᵣ) x

theorem prenex_iff (x : V) :
    Holds syntaxTests.isPrenex x ↔ IsPrenexHierarchy 𝚺 1 x := by
  change V ⊧/![x] (isPrenexHierarchy 𝚺 1).sigma.val ↔ _
  simp

theorem truth_iff (x : V) :
    Holds syntaxTests.partialTrue x ↔ PartialTrue 𝚺 1 x :=
  (PartialTrue.sigma_defined 0).df ![x]

/-- This equation also applies when the matrix code is nonstandard. -/
theorem truth_witness (x : V) :
    Holds syntaxTests.partialTrue x ↔
      ∃ θ ≤ x, x = qqExs θ ∧ ∃ y : V, BoundedSatisfied (y ∷ 0) θ := by
  rw [truth_iff]
  simp only [PartialTrue, qqToPrenex, qqQuant_sigma, PrenexSatisfied.sigma_succ_iff,
    PrenexSatisfied.zero_iff]

theorem code_quote (σ : ArithmeticSentence) : (code σ : V) = ⌜σ⌝ :=
  (Sentence.quote_eq_encode σ).symm

theorem recognize_quote (σ : ArithmeticSentence) :
    Holds syntaxTests.isPrenex (code σ : V) ↔ ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 σ := by
  rw [prenex_iff, code_quote]
  exact isPrenexHierarchy_quote_iff σ

theorem syntax_quotes (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    Quotes syntaxTests V where
  closed σ := by
    rw [closed_iff, code_quote]
    exact Language.IsSentence.quote σ
  prenex p := (recognize_quote p.val).mpr ⟨p, rfl⟩
  truth p := by
    rw [truth_iff, code_quote]
    exact partialTrue_quote_iff p

end

theorem syntax_correct : Correct syntaxTests where
  toQuotes := syntax_quotes ℕ
  decode x h := by
    obtain ⟨σ, eq⟩ := Language.IsSemisentence.sound ((closed_iff x).mp h)
    exact ⟨σ, (Sentence.quote_eq_encode_nat σ).symm.trans eq⟩
  recognize σ h := (recognize_quote (V := ℕ) σ).mp (by simpa using h)

theorem local_instance (Pr : Predicate)
    {σ : ArithmeticSentence} (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) :
    𝗜𝚺₁ ⊢ sentence syntaxTests Pr 🡒 Pr.val/[↑(code hσ.prenex.val)] 🡒 σ :=
  local_in_ISigmaOne Pr syntax_quotes hσ

end Cardinals.Triples.Reflection
end
