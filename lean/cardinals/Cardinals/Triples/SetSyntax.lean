module

public import Cardinals.Triples.Lower
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory

/-!
# Coding membership formulas in arithmetic

The membership language has no function symbols. Its two relation codes are 0
and 1, both at arity two. The same constructor is used to write a block axiom
and to apply the translated partial truth predicate to a set theoretic numeral.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Cardinals.Triples.Reflection

scoped instance setLanguage : (ℒₛₑₜ).LORDefinable where
  func := .mkSigma “k c. ⊥”
  rel := .mkSigma “k c. k = 2 ∧ (c = 0 ∨ c = 1)”
  func_iff := by
    intro k c
    simp
  rel_iff := by
    intro k c
    change (∃ r : Language.Set.Rel k, Encodable.encode r = c) ↔ _
    simp only [Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    suffices (∃ r : Language.Set.Rel k, Encodable.encode r = c) ↔
        k = 2 ∧ (c = 0 ∨ c = 1) by simpa
    constructor
    · rintro ⟨r, rfl⟩
      cases r
      · exact ⟨rfl, .inl rfl⟩
      · exact ⟨rfl, .inr rfl⟩
    · rintro ⟨rfl, rfl | rfl⟩
      · exact ⟨.eq, rfl⟩
      · exact ⟨.mem, rfl⟩

def applyNumber (φ : SetTheorySemisentence 1) (n : ℕ) : SetTheorySentence :=
  ∃¹ (Iteration.number n ⋏ φ)

def increment : SetTheorySemisentence 2 := “r p. !isSucc p r”

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def wrap (x y : V) := qqExs (qqAnd x y)

def wrapGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “z x y. ∃ a, !qqAndDef a x y ∧ !qqExsDef z a”

instance wrap_defined : 𝚺ᴬ₁-Function₂ (wrap : V → V → V) via wrapGraph :=
  .mk fun v => by simp [wrapGraph, wrap]

def numberPlan : PR.Blueprint 0 where
  zero := .mkSigma “y. y = ↑(Encodable.encode isEmpty)”
  succ := .mkSigma “y z n. !wrapGraph y z ↑(Encodable.encode increment)”

def numberRec : PR.Construction V numberPlan where
  zero _ := ⌜isEmpty⌝
  succ _ _ z := wrap z ⌜increment⌝
  zero_defined := .mk fun v => by simp [numberPlan, Sentence.quote_eq_encode]
  succ_defined := .mk fun v => by simp [numberPlan, Sentence.quote_eq_encode]

def numCode (n : V) : V := numberRec.result ![] n

instance numCode_defined : 𝚺ᴬ₁-Function₁ (numCode : V → V) via numberPlan.resultDef :=
  .mk fun v => by
    rw [numberRec.result_defined_iff]
    simp [numCode, Matrix.empty_eq]

theorem numCode_succ (n : V) :
    numCode (n+1) = wrap (numCode n) ⌜increment⌝ :=
  numberRec.result_succ _ _

theorem numCode_quote (n : ℕ) : numCode (n : V) = ⌜Iteration.number n⌝ := by
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    exact numberRec.result_zero _
  | succ n ih =>
    rw [Nat.cast_succ, numCode_succ, ih, Iteration.number, Sentence.quote_ex, Sentence.quote_and]
    have h : (Rew.subst (fun i : Fin 1 => Rew.emb ((![#0] : Fin 1 → ClosedSemiterm ℒₛₑₜ 2) i)) :
        Rew ℒₛₑₜ ℕ 1 ℕ 2) = Rew.castLE (by decide) := by
      apply Rew.ext
      · intro i
        obtain rfl := Subsingleton.elim i (0 : Fin 1)
        rfl
      · intro i
        rfl
    have a (φ : SetTheorySemisentence 1) :
        (⌜(φ/[#0] : SetTheorySemisentence 2)⌝ : V) = ⌜φ⌝ := by
      rw [Sentence.quote_def, Sentence.quote_def, Rewriting.emb_subst_eq_subst_emb]
      unfold Rewriting.subst
      rw [h, Semiformula.quote_castLE]
    rw [a]
    rfl

def application (φ : SetTheorySemisentence 1) (n : V) := wrap (numCode n) ⌜φ⌝

def applicationGraph (φ : SetTheorySemisentence 1) : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma “p n. ∃ m, !numberPlan.resultDef m n ∧ !wrapGraph p m ↑(Encodable.encode φ)”

instance application_defined (φ : SetTheorySemisentence 1) :
    𝚺ᴬ₁-Function₁ (application φ : V → V) via applicationGraph φ :=
  .mk fun _ => by simp [applicationGraph, application, Sentence.quote_eq_encode]

theorem application_quote (φ : SetTheorySemisentence 1) (n : ℕ) :
    application φ (n : V) = ⌜applyNumber φ n⌝ := by
  rw [application, numCode_quote, applyNumber, Sentence.quote_ex, Sentence.quote_and]
  rfl

end
end Cardinals.Triples.Reflection
end
