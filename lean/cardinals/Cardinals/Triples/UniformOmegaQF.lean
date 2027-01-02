module

public import Cardinals.Triples.UniformOmegaBoolean

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Cardinals.Triples.Reflection Cardinals.Omega
namespace Cardinals.Triples.UniformOmega
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {T : SetTheory} [T.Presentation 𝚺 1]

open Entailment
local notation "U" => Theory.internalize V T
local notation "Frm" => Bootstrapping.Semiformula V ℒₛₑₜ
local notation "bv'" => Bootstrapping.Semiterm.bvar
local notation "fv'" => Bootstrapping.Semiterm.fvar

/-- Zero precisely on trees without binders (on well-formed inputs).
A binder stops the test, even if its body has no binders. -/
def binderPlan : UformulaRec1.Blueprint where
  rel := .mkSigma “y n k r v. y = 0”
  nrel := .mkSigma “y n k r v. y = 0”
  verum := .mkSigma “y n. y = 0”
  falsum := .mkSigma “y n. y = 0”
  and := .mkSigma “y n p q u v. y = u + v”
  or := .mkSigma “y n p q u v. y = u + v”
  all := .mkSigma “y n p w. y = 1”
  exs := .mkSigma “y n p w. y = 1”
  allChanges := .mkSigma “m n i. m = n”
  exsChanges := .mkSigma “m n i. m = n”

def binderTest : UformulaRec1.Construction V binderPlan where
  rel _ _ _ _ := 0
  nrel _ _ _ _ := 0
  verum _ := 0
  falsum _ := 0
  and _ _ _ a b := a + b
  or _ _ _ a b := a + b
  all _ _ _ := 1
  exs _ _ _ := 1
  allChanges n _ := n
  exsChanges n _ := n
  rel_defined := .mk fun v => by simp [binderPlan]
  nrel_defined := .mk fun v => by simp [binderPlan]
  verum_defined := .mk fun v => by simp [binderPlan]
  falsum_defined := .mk fun v => by simp [binderPlan]
  and_defined := .mk fun v => by simp [binderPlan]
  or_defined := .mk fun v => by simp [binderPlan]
  all_defined := .mk fun v => by simp [binderPlan]
  exs_defined := .mk fun v => by simp [binderPlan]
  allChanges_defined := .mk fun v => by simp [binderPlan]
  exChanges_defined := .mk fun v => by simp [binderPlan]

def binders (p : V) := binderTest.result ℒₒᵣ 0 p

instance binders_definable : 𝚫ᴬ₁-Function₁ (binders : V → V) := by
  have h : 𝚺ᴬ₁-Function₂ (binderTest.result ℒₒᵣ : V → V → V) :=
    binderTest.result_defined.to_definable
  have d : 𝚺ᴬ₁-Function₁ (binders : V → V) := by unfold binders; definability
  exact d.graph_delta

def matrixBody {b : V} (hb : (ℒₒᵣ).IsSemisentence 1 b) : Frm 1 :=
  ⟨direct 1 b, by simpa using direct_typed hb.isSemiformula⟩

theorem body_shift {b : V} (hb : (ℒₒᵣ).IsSemisentence 1 b) :
    (matrixBody hb).shift = matrixBody hb :=
  Bootstrapping.Semiformula.ext (direct_closed hb).shift_eq

open scoped Cardinals.Triples.Internal

theorem constant_check (base : 𝗭 ⊆ T) (n : ℕ) (Q : SetTheorySemisentence 1)
    (h : ∀ W : World, W.carrier ⊧/![(n : W.N).val] Q) :
    Checks T (n : V) Q := by
  have ext : 𝗭 ⊢ ∀¹ (Iteration.number n 🡒 Q) := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    let W : World := ⟨M,inferInstance,inferInstance,inferInstance⟩
    simpa [numeral_value, show (n : M) = ofNat n from rfl] using h W
  have d := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base ext)
  have e : numberFormula (n : V) = ⌜Iteration.number n⌝ :=
    Bootstrapping.Semiformula.ext (numCode_quote _)
  rw [Checks, ← tprovable_iff_provable, numAt, e]
  simp only [LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply] at d
  simpa [atOne] using TProof.specialize! d (fv' 0)

theorem top_matches (base : 𝗭 ⊆ T) :
    Checks T (^⊤ : V) boundedCode ∧ MatchesAt T (^⊤ : V) ⊤ := by
  let n := Encodable.encode (⊤ : ArithmeticSentence)
  have en : (n : V) = ^⊤ := by rw [← Sentence.quote_eq_encode]; rfl
  have e (W : World) : (n : W.N) = ^⊤ := by rw [← Sentence.quote_eq_encode]; rfl
  rw [← en]
  constructor
  · apply constant_check base
    intro W
    rw [boundedCode_iff, e]
    simp
  have ext : 𝗭 ⊢ ∀¹ ∀¹ (((dom0 ⇜ ![#0]) ⋏ (Iteration.number n ⇜ ![#1])) 🡒 sat) := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    let W : World := ⟨M,inferInstance,inferInstance,inferInstance⟩
    suffices ∀ i : M, i ∈ ω → (M ⊧/![i,ofNat n] sat) by
      simpa [dom0, show translation.domain = Omega.domain from rfl, Omega.domain,
        Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq] using this
    intro i hi
    have z := (sat_iff W ⟨i,(dom_iff _).mpr hi⟩ (n : W.N))
    rw [numeral_value, e] at z
    exact z.mpr (BoundedSatisfied.verum _)
  have d := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base ext)
  simp only [LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply, LCWQIsoGödelQuote.and, typed_sub] at d
  have a : numberFormula (n : V) = ⌜Iteration.number n⌝ :=
    Bootstrapping.Semiformula.ext (numCode_quote _)
  rw [MatchesAt, ← tprovable_iff_provable, numAt, a]
  refine C_trans (CK_of_C_of_C (C_trans and₁ and₁) and₂) ?_
  simpa [atOne, atTwo, Bootstrapping.Semiformula.substs_substs] using
    TProof.specialize₂! d (fv' 0) (fv' 1)

theorem bot_matches (base : 𝗭 ⊆ T) :
    Checks T (^⊥ : V) boundedCode ∧ MatchesAt T (^⊥ : V) ⊥ := by
  constructor
  · rw [← Sentence.quote_falsum (L := ℒₒᵣ) (n := 0), Sentence.quote_eq_encode]
    apply constant_check base
    intro W
    rw [boundedCode_iff, ← Sentence.quote_eq_encode, Sentence.quote_falsum]
    simp
  · rw [MatchesAt, ← tprovable_iff_provable, atVar, Bootstrapping.Semiformula.substs_falsum]
    exact C_trans (C_trans and₁ and₂) efq

end Cardinals.Triples.UniformOmega
end
