module

public import Cardinals.Bounds
public import Foundation.FirstOrder.Arithmetic.Induction.Equiv
public import Foundation.FirstOrder.Arithmetic.Prenex
public import Foundation.FirstOrder.Syntax.Classical.Coding

/-!
# A Π₂ sentence for Σ₁ reflection along the ω translation

We use Foundation's coding of arithmetic sentences and its prenex normalization
theorem. Three unary formulas for syntax and partial truth are parameters. These
slots are intended for the Σ₁ components of 'isSentence' and 'isPrenexHierarchy'
and the formula 'partialTrue 𝚺 0'. The fourth formula expresses provability of the
ω translation in the target set theory. This file does not construct those
formulas or assert their correctness.

The standard equivalence needs correctness only on ℕ. The evaluation and
complexity theorems have no correctness hypotheses.
-/

@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Reflection

abbrev Predicate := 𝚺ᴬ₁.Semisentence 1
abbrev Prenex := ℬ[<, ℒₒᵣ].Prenex 𝚺 1 Empty 0

def code (σ : ArithmeticSentence) : ℕ := Encodable.encode σ

theorem code_injective : Function.Injective code := Encodable.encode_injective

structure Coding where
  isSentence : Predicate
  isPrenex : Predicate
  partialTrue : Predicate

def premise (c : Coding) (Pr : Predicate) : Predicate :=
  .mkSigma (c.isSentence.val ⋏ c.isPrenex.val ⋏ Pr.val)
    (.and c.isSentence.sigma_prop (.and c.isPrenex.sigma_prop Pr.sigma_prop))

/-- A single sentence quantifying over arithmetic sentence codes. -/
def sentence (c : Coding) (Pr : Predicate) : ArithmeticSentence :=
  ∀¹ ((premise c Pr).val 🡒 c.partialTrue.val)

theorem piTwo (c : Coding) (Pr : Predicate) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚷 2 (sentence c Pr) :=
  .all (Bounding.Hierarchy.imp_iff.mpr
    ⟨(premise c Pr).sigma_prop.accum _, c.partialTrue.sigma_prop.accum _⟩)

section Model

variable {V : Type*} [ORingStructure V]

def Holds (P : Predicate) (x : V) : Prop := V ⊧/![x] P.val

/-- Evaluation works even below IΣ₁. Every code in the model is tested. -/
theorem sentence_iff (c : Coding) (Pr : Predicate) :
    (V↓[ℒₒᵣ] ⊧ sentence c Pr) ↔ ∀ x : V,
      Holds c.isSentence x ∧ Holds c.isPrenex x ∧ Holds Pr x → Holds c.partialTrue x := by
  simp [sentence, premise, Holds]

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Quote correctness concerns only the standard syntactic objects.
It imposes no external decoding of nonstandard elements. -/
structure Quotes (c : Coding) (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop where
  closed : ∀ σ : ArithmeticSentence, Holds c.isSentence (code σ : V)
  prenex : ∀ p : Prenex, Holds c.isPrenex (code p.val : V)
  truth : ∀ p : Prenex, Holds c.partialTrue (code p.val : V) ↔ V↓[ℒₒᵣ] ⊧ p.val

theorem quoted {c : Coding} {Pr : Predicate} (q : Quotes c V)
    (r : V↓[ℒₒᵣ] ⊧ sentence c Pr) (p : Prenex) (d : Holds Pr (code p.val : V)) :
    V↓[ℒₒᵣ] ⊧ p.val :=
  (q.truth p).mp ((sentence_iff c Pr).mp r _ ⟨q.closed _, q.prenex p, d⟩)

end Model

/-- Assuming quote correctness in every IΣ₁ model, each local instance follows
in IΣ₁, with the code taken after prenex normalization. -/
theorem local_in_ISigmaOne {c : Coding} (Pr : Predicate)
    (q : ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁], Quotes c V)
    {σ : ArithmeticSentence} (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ) :
    𝗜𝚺₁ ⊢ sentence c Pr 🡒 Pr.val/[↑(code hσ.prenex.val)] 🡒 σ := by
  have eq : 𝗜𝚺₁ ⊢ σ 🡘 hσ.prenex.val := by simpa using hσ.provable_prenex 𝗜𝚺₁
  apply Arithmetic.complete.{0}
  intro M _ _
  have equiv := models_of_provable (M := M) inferInstance eq
  simp only [models_iff, LogicalConnective.HomClass.map_iff, LogicalConnective.Prop.iff_eq] at equiv
  apply Semantics.Imp.models_imply.mpr
  intro r
  apply Semantics.Imp.models_imply.mpr
  intro d
  apply equiv.mpr
  apply quoted (q M) r hσ.prenex
  simpa [Holds] using d

/-- The two reverse syntax checks are needed only over the standard naturals. -/
structure Correct (c : Coding) : Prop extends Quotes c ℕ where
  decode : ∀ x : ℕ, Holds c.isSentence x → ∃ σ, code σ = x
  recognize : ∀ σ : ArithmeticSentence, Holds c.isPrenex (code σ) →
    ℬ[<, ℒₒᵣ].PrenexHierarchy 𝚺 1 σ

/-- Exactness is needed only on actual arithmetic sentence codes. -/
def Exact (Pr : Predicate) (T : SetTheory) : Prop :=
  ∀ σ : ArithmeticSentence, Holds Pr (code σ) ↔ T ⊢ Omega.translation.translate σ

theorem of_reflection {c : Coding} {Pr : Predicate} {T : SetTheory}
    (a : Correct c) (e : Exact Pr T) (r : ArithmeticReflection T) :
    ℕ↓[ℒₒᵣ] ⊧ sentence c Pr := by
  apply (sentence_iff c Pr).mpr
  rintro x ⟨sent,pre,proved⟩
  obtain ⟨σ,rfl⟩ := a.decode x sent
  obtain ⟨p,rfl⟩ := a.recognize σ pre
  simpa using (a.truth p).mpr (r p.val Bounding.Prenex.val_hierarchy ((e p.val).mp proved))

/-- Prenex normalization takes place in PA. Its forward implication transfers
to every extension of Zermelo set theory by the project's fixed interpretation of arithmetic. -/
theorem of_prenex {T : SetTheory} (base : 𝗭 ⊆ T)
    (h : ∀ p : ℬ[<, ℒₒᵣ].Prenex 𝚺 1 Empty 0,
      T ⊢ Omega.translation.translate p.val → ℕ↓[ℒₒᵣ] ⊧ p.val) : ArithmeticReflection T := by
  intro σ hσ d
  have eq : 𝗣𝗔 ⊢ σ 🡘 hσ.prenex.val := by simpa using hσ.provable_prenex 𝗣𝗔
  have ar : 𝗣𝗔 ⊢ σ 🡒 hσ.prenex.val := by
    apply Arithmetic.complete.{0}
    intro M _ _
    have equiv := models_of_provable (M := M) inferInstance eq
    simp only [models_iff, LogicalConnective.HomClass.map_iff, LogicalConnective.Prop.iff_eq] at equiv
    exact Semantics.Imp.models_imply.mpr equiv.mp
  have set : 𝗭 ⊢ Omega.translation.translate σ 🡒
      Omega.translation.translate hσ.prenex.val := by simpa using Omega.transfer_z ar
  have den := Entailment.mdp (Entailment.Axiomatized.weakening base set) d
  exact (hσ.models_prenex ![] Empty.elim).mp (h _ den)

/-- Covers the full external hierarchy, including Σ₁ sentences outside prenex form. -/
theorem standard_iff {c : Coding} {Pr : Predicate} {T : SetTheory}
    (base : 𝗭𝗙𝗖 ⊆ T) (a : Correct c) (e : Exact Pr T) :
    (ℕ↓[ℒₒᵣ] ⊧ sentence c Pr) ↔ ArithmeticReflection T :=
  ⟨fun r => of_prenex (Set.Subset.trans Omega.z_subset_zfc base) (fun p d => quoted a.toQuotes r p (by simpa using (e p.val).mpr d)),
    of_reflection a e⟩

theorem scheme_iff {c : Coding} {Pr : Predicate} {A : ℕ → SetTheorySentence}
    (a : Correct c) (e : Exact Pr (zfcScheme A)) :
    (ℕ↓[ℒₒᵣ] ⊧ sentence c Pr) ↔
      ∀ n, ArithmeticReflection (Schemes.stage 𝗭𝗙𝗖 A n) :=
  (standard_iff Set.subset_union_left a e).trans (reflects_zfcScheme_iff A _)

end Cardinals.Triples.Reflection
end
