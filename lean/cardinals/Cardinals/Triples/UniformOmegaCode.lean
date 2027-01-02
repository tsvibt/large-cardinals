module

public import Cardinals.Triples.UniformOmegaTerm

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Cardinals.Triples.Reflection Cardinals.Omega

namespace Cardinals.Triples.UniformOmega
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def relation (r : (ℒₒᵣ).Rel 2) : SetTheorySemisentence 2 :=
  (translation.rel r).operator ![#0, #1]

def atomicCode (n r v : V) :=
  bindPair (premises 2 n (term n v.[0]) (term n v.[1]))
    (if r = 0 then ⌜relation .eq⌝ else ⌜relation .lt⌝)

def atomicGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y n r v. ∃ a b s t p, !nthDef a v 0 ∧ !nthDef b v 1 ∧
    !termGraph s n a ∧ !termGraph t n b ∧ !(premisesGraph 2) p n s t ∧
    (r = 0 → !bindPairGraph y p ↑(Encodable.encode (relation .eq))) ∧
    (¬r = 0 → !bindPairGraph y p ↑(Encodable.encode (relation .lt)))”

instance atomic_defined : 𝚺ᴬ₁-Function₃ (atomicCode : V → V → V → V) via atomicGraph :=
  .mk fun v => by
    simp only [atomicGraph, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    by_cases h : v 2 = 0 <;> simp [atomicCode, h, Sentence.quote_eq_encode]

def plan (g : ℕ) : UformulaRec1.Blueprint where
  rel := .mkSigma “y n k r v. !atomicGraph y n r v”
  nrel := .mkSigma “y n k r v. ∃ p, !atomicGraph p n r v ∧ !(negGraph ℒₛₑₜ) y p”
  verum := .mkSigma “y n. !qqVerumDef y”
  falsum := .mkSigma “y n. !qqFalsumDef y”
  and := .mkSigma “y n p q u v. !qqAndDef y u v”
  or := .mkSigma “y n p q u v. !qqOrDef y u v”
  all := .mkSigma “y n p w. ∃ u t, !nthDef u w 0 ∧
    !(impGraph ℒₛₑₜ) t ↑g u ∧ !qqAllDef y t”
  exs := .mkSigma “y n p w. ∃ u t, !nthDef u w 0 ∧
    !qqAndDef t ↑g u ∧ !qqExsDef y t”
  allChanges := .mkSigma “m n i. m = n + 1”
  exsChanges := .mkSigma “m n i. m = n + 1”

def compilerAux (g : ℕ) : UformulaRec1.Construction V (plan g) where
  rel n _ r v := atomicCode n r v
  nrel n _ r v := neg ℒₛₑₜ (atomicCode n r v)
  verum _ := ^⊤
  falsum _ := ^⊥
  and _ _ _ u v := u ^⋏ v
  or _ _ _ u v := u ^⋎ v
  all _ _ w := qqAll (imp ℒₛₑₜ (g : V) w.[0])
  exs _ _ w := qqExs (qqAnd (g : V) w.[0])
  allChanges n _ := n + 1
  exsChanges n _ := n + 1
  rel_defined := .mk fun v => by
    simp only [plan, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    simp
  nrel_defined := .mk fun v => by
    simp only [plan, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    simp
  verum_defined := .mk fun v => by
    simp only [plan, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    simp
  falsum_defined := .mk fun v => by
    simp only [plan, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    simp
  and_defined := .mk fun v => by
    simp only [plan, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    simp
  or_defined := .mk fun v => by
    simp only [plan, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    simp
  all_defined := .mk fun v => by
    simp only [plan, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    simp
  exs_defined := .mk fun v => by
    simp only [plan, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    simp
  allChanges_defined := .mk fun v => by
    simp only [plan, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    simp
  exChanges_defined := .mk fun v => by
    simp only [plan, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    simp

def compiler : UformulaRec1.Construction V (plan (Encodable.encode dom0)) :=
  compilerAux _

/-- The parameter counts ambient bound variables, including the prenex prefix. -/
def direct (n p : V) := compiler.result ℒₒᵣ n p

def directGraph : 𝚺ᴬ₁.Semisentence 3 := (plan (Encodable.encode dom0)).result ℒₒᵣ

instance direct_defined : 𝚺ᴬ₁-Function₂ (direct : V → V → V) via directGraph :=
  compiler.result_defined

instance direct_definable : 𝚺ᴬ₁-Function₂ (direct : V → V → V) :=
  direct_defined.to_definable

variable {p q k r v : V}

theorem direct_rel (n : V) (hr : (ℒₒᵣ).IsRel k r) (hv : IsUTermVec ℒₒᵣ k v) :
    direct n (^rel k r v) = atomicCode n r v := by simp [direct, compiler, compilerAux, hr, hv]

theorem direct_nrel (n : V) (hr : (ℒₒᵣ).IsRel k r) (hv : IsUTermVec ℒₒᵣ k v) :
    direct n (^nrel k r v) = neg ℒₛₑₜ (atomicCode n r v) := by simp [direct, compiler, compilerAux, hr, hv]

theorem direct_verum (n : V) : direct n ^⊤ = ^⊤ := by simp [direct, compiler, compilerAux]

theorem direct_falsum (n : V) : direct n ^⊥ = ^⊥ := by simp [direct, compiler, compilerAux]

theorem direct_and (n : V) (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) :
    direct n (p ^⋏ q) = direct n p ^⋏ direct n q := by simp [direct, compiler, compilerAux, hp, hq]

theorem direct_or (n : V) (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) :
    direct n (p ^⋎ q) = direct n p ^⋎ direct n q := by simp [direct, compiler, compilerAux, hp, hq]

theorem direct_all (n : V) (hp : IsUFormula ℒₒᵣ p) :
    direct n (^∀ p) = qqAll (imp ℒₛₑₜ ⌜dom0⌝ (direct (n+1) p)) := by
  simp [direct, compiler, compilerAux, hp, Sentence.quote_eq_encode]

theorem direct_ex (n : V) (hp : IsUFormula ℒₒᵣ p) :
    direct n (^∃ p) = qqExs (qqAnd ⌜dom0⌝ (direct (n+1) p)) := by
  simp [direct, compiler, compilerAux, hp, Sentence.quote_eq_encode]

end Cardinals.Triples.UniformOmega
end
