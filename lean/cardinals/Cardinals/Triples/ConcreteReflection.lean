module

public import Cardinals.Triples.AxiomTests
public import Cardinals.Triples.Upper
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.D1

/-!
# One arithmetic sentence for the lower bound

At input x the conclusion of the coded set proof is the fixed ω-translation of
partial Σ₁ truth applied to the set numeral x. This avoids a compiler translating
an arbitrary arithmetic syntax tree. On each standard prenex input Zermelo set theory proves
equivalence to the project's direct translation, even in models with nonstandard
ω. Prenex normalization then recovers reflection for the entire Σ₁ hierarchy.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Cardinals.Triples.Reflection
open Cardinals.Omega

def assertion := translation.translate syntaxTests.partialTrue.val

def proofTest (T : SetTheory) [T.Presentation 𝚺 1] : Predicate := .mkSigma
  “x. ∃ p, !(applicationGraph assertion) p x ∧ !(provable T) p”

section
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable (T : SetTheory) [T.Presentation 𝚺 1]

theorem proofTest_iff (x : M) :
    Holds (proofTest T) x ↔ Provable T (application assertion x) := by
  simp only [Holds, proofTest, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
  simp

theorem proofTest_nat (n : ℕ) :
    Holds (proofTest T) n ↔ T ⊢ applyNumber assertion n := by
  have e := application_quote (V := ℕ) assertion n
  rw [natCast_nat] at e
  rw [proofTest_iff, e, provable_iff_provable]

theorem proofTest_of_proof (n : ℕ) (d : T ⊢ applyNumber assertion n) :
    Holds (proofTest T) (n : M) := by
  rw [proofTest_iff, application_quote]
  exact internalize_provability d

end

section
open scoped Cardinals.Triples.Internal
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
local notation "N" => translation.Model V

theorem numeral_value (n : ℕ) : (n : N).val = (n : V) := by
  induction n with
  | zero => rw [Nat.cast_zero, Omega.Internal.val_zero, cast_zero_def]
  | succ n ih =>
    rw [Nat.cast_succ, Omega.Internal.val_add, Omega.Internal.val_one, ih,
      plus_one (ofNat_mem_ω n), num_succ_def]

theorem assertion_iff (n : ℕ) :
    (V↓[ℒₛₑₜ] ⊧ applyNumber assertion n) ↔ Holds syntaxTests.partialTrue (n : N) := by
  have h := DirectTranslation.Model.evalb_singleton_translate_iff
    (π := translation) (φ := syntaxTests.partialTrue.val) (x := (n : N))
  rw [Triples.Internal.same, numeral_value] at h
  simpa [applyNumber, assertion, Holds, show (n : V) = ofNat n from rfl] using h

theorem translated_iff (p : Prenex) :
    (V↓[ℒₛₑₜ] ⊧ applyNumber assertion (code p.val)) ↔
      V↓[ℒₛₑₜ] ⊧ translation.translate p.val := by
  rw [assertion_iff, DirectTranslation.Model.translate_iff, Triples.Internal.same]
  exact (syntax_quotes N).truth p

end

theorem translates (p : Prenex) :
    𝗭 ⊢ applyNumber assertion (code p.val) 🡘 translation.translate p.val := by
  apply SetTheory.complete.{0}
  intro V _ _ _
  simpa only [models_iff, LogicalConnective.HomClass.map_iff, LogicalConnective.Prop.iff_eq]
    using translated_iff (V := V) p

section
variable {T : SetTheory} [T.Presentation 𝚺 1]

theorem proofTest_exact (base : 𝗭 ⊆ T) (p : Prenex) :
    Holds (proofTest T) (code p.val) ↔ T ⊢ translation.translate p.val := by
  rw [proofTest_nat]
  have h := Entailment.Axiomatized.weakening base (translates p)
  exact ⟨fun d => Entailment.mdp (Entailment.mdp Entailment.and₁ h) d,
    fun d => Entailment.mdp (Entailment.mdp Entailment.and₂ h) d⟩

/-- No choice of coding or hypothesis of arithmetic soundness is required. -/
theorem reflection_iff (base : 𝗭 ⊆ T) :
    (ℕ↓[ℒₒᵣ] ⊧ sentence syntaxTests (proofTest T)) ↔ ArithmeticReflection T := by
  constructor
  · intro h
    apply of_prenex base
    intro p d
    exact quoted (syntax_quotes ℕ) h p (by simpa using (proofTest_exact base p).mpr d)
  · intro h
    apply (sentence_iff _ _).mpr
    rintro x ⟨hc,hp,hd⟩
    obtain ⟨σ,rfl⟩ := syntax_correct.decode x hc
    obtain ⟨p,rfl⟩ := syntax_correct.recognize σ hp
    simpa using ((syntax_quotes ℕ).truth p).mpr
      (h p.val Bounding.Prenex.val_hierarchy ((proofTest_exact base p).mp hd))

end

/-- A single closed sentence, including the proof predicate for the whole scheme. -/
def rfn : ArithmeticSentence := sentence syntaxTests (proofTest Iteration.theory)

theorem rfn_piTwo : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 2 rfn := piTwo _ _

theorem rfn_iff :
    (ℕ↓[ℒₒᵣ] ⊧ rfn) ↔ ∀ i, ArithmeticReflection (Iteration.single i) :=
  (reflection_iff (T := Iteration.theory) (Set.Subset.trans z_subset_zfc Set.subset_union_left)).trans Iteration.reflection_iff

theorem rfn_local {σ : ArithmeticSentence} (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) :
    𝗜𝚺₁ ⊢ rfn 🡒 (proofTest Iteration.theory).val/[↑(code hσ.prenex.val)] 🡒 σ :=
  local_instance _ hσ

theorem rfn_of_trials (h : Interprets syntaxTests (proofTest Iteration.theory)) :
    𝗣𝗔 ⊢ F 🡒 rfn :=
  lower_of_trials h

end Cardinals.Triples.Reflection
end
