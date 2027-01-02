module

public import Cardinals.Triples.UniformOmegaVector
public import Cardinals.Triples.SetSyntax

/-! The graph of a coded arithmetic term has an extra result variable at zero.
Binary functions use the order (left, right, result, old context). -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Cardinals.Triples.Reflection Cardinals.Omega

namespace Cardinals.Triples.UniformOmega
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def dom0 : SetTheorySemisentence 1 := translation.domain.operator ![#0]
def dom1 : SetTheorySemisentence 2 := translation.domain.operator ![#1]

def constant (f : (ℒₒᵣ).Func 0) : SetTheorySemisentence 1 :=
  ⊤ 🡒 (translation.func f).operator ![#0]

def operation (f : (ℒₒᵣ).Func 2) : SetTheorySemisentence 3 :=
  (translation.func f).operator ![#2, #0, #1]

def argument (d i : ℕ) (n a : V) : V := subst ℒₛₑₜ (slots d i n) a

def argumentGraph (d i : ℕ) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y n a. ∃ t v w, !qqBvarDef t ↑i ∧ !(offsetGraph d) v n ∧
    !adjoinDef w t v ∧ !(substsGraph ℒₛₑₜ) y w a”

instance argument_defined (d i : ℕ) :
    𝚺ᴬ₁-Function₂ (argument d i : V → V → V) via argumentGraph d i :=
  .mk fun v => by simp [argumentGraph, argument, slots]

def premises (d : ℕ) (n a b : V) : V :=
  (⌜dom0⌝ ^⋏ argument d 0 n a) ^⋏ ((⌜dom1⌝ ^⋏ argument d 1 n b) ^⋏ ^⊤)

def premisesAux (d s t₁ : ℕ) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y n a b. ∃ u v p q t r,
    !(argumentGraph d 0) u n a ∧ !(argumentGraph d 1) v n b ∧
    !qqAndDef p ↑s u ∧ !qqAndDef q ↑t₁ v ∧
    !qqVerumDef t ∧ !qqAndDef r q t ∧ !qqAndDef y p r”

private theorem premises_aux (d s t : ℕ) :
    𝚺ᴬ₁-Function₃ (fun n a b : V =>
      ((s : V) ^⋏ argument d 0 n a) ^⋏ (((t : V) ^⋏ argument d 1 n b) ^⋏ ^⊤))
      via premisesAux d s t :=
  .mk fun v => by simp [premisesAux]

def premisesGraph (d : ℕ) := premisesAux d (Encodable.encode dom0) (Encodable.encode dom1)

instance premises_defined (d : ℕ) :
    𝚺ᴬ₁-Function₃ (premises d : V → V → V → V) via premisesGraph d := by
  unfold premises premisesGraph
  simp only [Sentence.quote_eq_encode]
  exact premises_aux _ _ _

def bindPair (p q : V) := qqAll (qqAll (imp ℒₛₑₜ p q))

def bindPairGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y p q. ∃ t u, !(impGraph ℒₛₑₜ) t p q ∧ !qqAllDef u t ∧ !qqAllDef y u”

instance bindPair_defined : 𝚺ᴬ₁-Function₂ (bindPair : V → V → V) via bindPairGraph :=
  .mk fun v => by simp [bindPairGraph, bindPair]

def binary (n f a b : V) :=
  bindPair (premises 3 n a b)
    (if f = 0 then ⌜operation .add⌝ else ⌜operation .mul⌝)

def outputEq (x : V) : V := qqRel 2 0 ?[^#0, x]

def outputEqGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “y x. ∃ t v, !qqBvarDef t 0 ∧ !mkVec₂Def v t x ∧ !qqRelDef y 2 0 v”

instance outputEq_defined : 𝚺ᴬ₁-Function₁ (outputEq : V → V) via outputEqGraph :=
  .mk fun v => by simp [outputEq, outputEqGraph]

def termPlan : Language.TermRec.Blueprint 1 where
  bvar := .mkSigma “y z n. ∃ t, !qqBvarDef t (z + 1) ∧ !outputEqGraph y t”
  fvar := .mkSigma “y x n. ∃ t, !qqFvarDef t x ∧ !outputEqGraph y t”
  func := .mkSigma “y k f v w n.
    (k = 0 → ((f = 0 → y = ↑(Encodable.encode (constant .zero))) ∧
      (¬f = 0 → y = ↑(Encodable.encode (constant .one))))) ∧
    (¬k = 0 → ∃ a b p, !nthDef a w 0 ∧ !nthDef b w 1 ∧ !(premisesGraph 3) p n a b ∧
      (f = 0 → !bindPairGraph y p ↑(Encodable.encode (operation .add))) ∧
      (¬f = 0 → !bindPairGraph y p ↑(Encodable.encode (operation .mul))))”

def termRec : Language.TermRec.Construction V termPlan where
  bvar _ z := outputEq (^#(z+1))
  fvar _ x := outputEq (^&x)
  func param k f _ w :=
    if k = 0 then (if f = 0 then ⌜constant .zero⌝ else ⌜constant .one⌝)
    else binary (param 0) f w.[0] w.[1]
  bvar_defined := .mk fun v => by simp [termPlan]
  fvar_defined := .mk fun v => by simp [termPlan]
  func_defined := .mk fun v => by
    simp only [termPlan, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    by_cases hk : v 1 = 0 <;> by_cases hf : v 2 = 0 <;>
      simp [hk, hf, binary, Sentence.quote_eq_encode]

def term (n t : V) := termRec.result ℒₒᵣ ![n] t

def termGraph : 𝚺ᴬ₁.Semisentence 3 :=
  (termPlan.result ℒₒᵣ).rew (Rew.subst ![#0, #2, #1])

instance term_defined : 𝚺ᴬ₁-Function₂ (term : V → V → V) via termGraph :=
  .mk fun v => by
    simpa [termGraph, term, Matrix.constant_eq_singleton, Matrix.comp_vecCons']
      using termRec.result_defined.defined ![v 0, v 2, v 1]

instance term_definable : 𝚺ᴬ₁-Function₂ (term : V → V → V) :=
  term_defined.to_definable

theorem term_bvar (n z : V) : term n (^#z) = outputEq (^#(z+1)) := by
  simp [term, termRec]

theorem term_fvar (n x : V) : term n (^&x) = outputEq (^&x) := by
  simp [term, termRec]

theorem term_nullary (n : V) {f v : V} (hf : (ℒₒᵣ).IsFunc 0 f)
    (hv : IsUTermVec ℒₒᵣ 0 v) :
    term n (^func 0 f v) = if f = 0 then ⌜constant .zero⌝ else ⌜constant .one⌝ := by
  rw [term, termRec.result_func' hf hv]
  simp [termRec]

theorem term_binary (n : V) {f v : V} (hf : (ℒₒᵣ).IsFunc 2 f)
    (hv : IsUTermVec ℒₒᵣ 2 v) :
    term n (^func 2 f v) = binary n f (term n v.[0]) (term n v.[1]) := by
  unfold term
  rw [termRec.result_func' hf hv]
  have h₀ := termRec.nth_resultVec ℒₒᵣ ![n] hv (i := 0) (by simp)
  have h₁ := termRec.nth_resultVec ℒₒᵣ ![n] hv (i := 1) (by simp)
  simp only [termRec] at h₀ h₁ ⊢
  simp [h₀, h₁]

end Cardinals.Triples.UniformOmega
end
