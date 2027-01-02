module

public import Cardinals.Triples.StageUnion

/-! Coding the literal stages, including the formula-as-function expansion
in the iteration step. The recursion variable lives in the arithmetic model. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection
open FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Cardinals.Triples.StageUnion
open Construct Reflection
set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem imply {m : ℕ} (φ ψ : SetTheorySemisentence m) :
    (⌜φ 🡒 ψ⌝ : V) = imp ℒₛₑₜ ⌜φ⌝ ⌜ψ⌝ := by
  simp only [Sentence.quote_def, LogicalConnective.HomClass.map_imply]
  exact congrArg Bootstrapping.Semiformula.val (LCWQIsoGödelQuote.imply _ _)

private theorem substitute {m k : ℕ} (φ : SetTheorySemisentence m)
    (w : Fin m → ClosedSemiterm ℒₛₑₜ k) :
    (⌜φ ⇜ w⌝ : V) = subst ℒₛₑₜ (vecCode (fun i => Rew.emb (w i)) : V) ⌜φ⌝ := by
  rw [Sentence.quote_def, Sentence.quote_def, Rewriting.emb_subst_eq_subst_emb]
  rw [vecCode, ← Semiterm.quote_eq_encode']
  exact congrArg Bootstrapping.Semiformula.val (Semiformula.typed_quote_substs _ _)

def rootPair : SetTheorySemisentence 3 := f“R k a. !kpair.dfn k a ∈ R”
def memberPair : SetTheorySemisentence 5 := f“d x R k a. !kpair.dfn x d ∈ R”
def hits : SetTheorySemisentence 5 :=
  f“d x R k a. ∀ b ∈ d, ∀ C, !allSets C → !Iteration.Club.dfn x C →
    ∃ y ∈ C, b ∈ y ∧ !kpair.dfn y b ∈ R”

/-- Both inputs to the binary predicate are the same x. -/
def inputs : SetTheorySemisentence 7 :=
  let ψ : SetTheorySemisentence 6 := “#0 = #2”
  Matrix.conj fun i : Fin 2 =>
    Rewriting.subst ψ (#(i.addCast 5) :> fun j => #(j.addNat 2))

def stepCode (z : V) : V :=
  qqExs (qqAnd ⌜rootPair⌝ (qqAll (qqAll (imp ℒₛₑₜ ⌜memberPair⌝
    (qqAnd (qqAll (qqAll (imp ℒₛₑₜ ⌜inputs⌝ z))) ⌜hits⌝)))))

theorem step_quote (P : SetTheorySemisentence 2) :
    stepCode (⌜P⌝ : V) = ⌜Iteration.throughDef P allSets⌝ := by
  have cast : (⌜(P ⇜ (fun i => #(i.addCast 5)) : SetTheorySemisentence 7)⌝ : V) = ⌜P⌝ := by
    have h : (Rew.subst (fun i : Fin 2 => Rew.emb (#(i.addCast 5) : ClosedSemiterm ℒₛₑₜ 7)) :
        Rew ℒₛₑₜ ℕ 2 ℕ 7) = Rew.castLE (by decide) := by
      apply Rew.ext
      · intro i
        rfl
      · intro i
        rfl
    rw [Sentence.quote_def, Sentence.quote_def, Rewriting.emb_subst_eq_subst_emb]
    unfold Rewriting.subst
    rw [h, Semiformula.quote_castLE]
  have eq : Iteration.throughDef P allSets =
      ∃¹ (rootPair ⋏ (∀¹ ∀¹ (memberPair 🡒
        (∀¹ ∀¹ (inputs 🡒 (P ⇜ (fun i => #(i.addCast 5)) : SetTheorySemisentence 7))) ⋏ hits))) := by
    rfl
  rw [eq]
  simp only [Sentence.quote_ex, Sentence.quote_and, Sentence.quote_all, imply, cast]
  rfl

def stepGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “p z. ∃ a b c d e f g h,
    !(impGraph ℒₛₑₜ) a ↑(Encodable.encode inputs) z ∧ !qqAllDef b a ∧ !qqAllDef c b ∧
    !qqAndDef d c ↑(Encodable.encode hits) ∧ !(impGraph ℒₛₑₜ) e ↑(Encodable.encode memberPair) d ∧
    !qqAllDef f e ∧ !qqAllDef g f ∧ !qqAndDef h ↑(Encodable.encode rootPair) g ∧ !qqExsDef p h”

instance step_defined : 𝚺ᴬ₁-Function₁ (stepCode : V → V) via stepGraph :=
  .mk fun _ => by simp [stepGraph, stepCode, Sentence.quote_eq_encode]

def plan : PR.Blueprint 0 where
  zero := .mkSigma “y. y = ↑(Encodable.encode strongThroughDef)”
  succ := .mkSigma “y z n. !stepGraph y z”

def recursion : PR.Construction V plan where
  zero _ := ⌜strongThroughDef⌝
  succ _ _ z := stepCode z
  zero_defined := .mk fun v => by simp [plan, Sentence.quote_eq_encode]
  succ_defined := .mk fun v => by simp [plan]

def testCode (n : V) : V := recursion.result ![] n

instance test_defined : 𝚺ᴬ₁-Function₁ (testCode : V → V) via plan.resultDef :=
  .mk fun v => by
    rw [recursion.result_defined_iff]
    simp [testCode, Matrix.empty_eq]

theorem test_succ (n : V) : testCode (n+1) = stepCode (testCode n) :=
  recursion.result_succ _ _

theorem test_quote (n : ℕ) :
    testCode (n : V) = ⌜Iteration.test strongThroughDef allSets n⌝ := by
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    exact recursion.result_zero _
  | succ n ih => rw [Nat.cast_succ,test_succ,ih,step_quote,Iteration.test]

def ord : SetTheorySemisentence 1 := “a. !IsOrdinal.dfn a”
def above : SetTheorySemisentence 2 := “k a. a ∈ k”
def club : SetTheorySemisentence 2 := “D k. !Iteration.Club.dfn k D”
def bound : SetTheorySemisentence 2 := “a k. a ∈ k”
def boundClub : SetTheorySemisentence 3 := “a D k. a ∈ k”
def inSet : SetTheorySemisentence 3 := “y a k. y ∈ k”
def inClub : SetTheorySemisentence 4 := “y a D k. y ∈ D”
def larger : SetTheorySemisentence 3 := “y a k. a ∈ y”
def largerClub : SetTheorySemisentence 4 := “y a D k. a ∈ y”

def diagonalVec := vecCode (k := 1) ![#0,#0]
def successVec := vecCode (k := 2) ![#0]

def successCode (z : V) : V :=
  let d := subst ℒₛₑₜ ↑diagonalVec z
  qqAnd d (qqAnd
    (qqAll (imp ℒₛₑₜ ⌜bound⌝ (qqExs (qqAnd ⌜inSet⌝ (qqAnd ⌜larger⌝ d)))))
    (qqAll (imp ℒₛₑₜ ⌜club⌝ (qqAll (imp ℒₛₑₜ ⌜boundClub⌝
      (qqExs (qqAnd ⌜inClub⌝ (qqAnd ⌜largerClub⌝ d))))))))

theorem success_quote (n : ℕ) :
    successCode (testCode (n : V)) = ⌜stageSuccessDef n⌝ := by
  rw [test_quote]
  simp only [stageSuccessDef, Semiformula.ballMem, ball, Semiformula.bexsMem, bexs,
    Sentence.quote_all, Sentence.quote_ex, Sentence.quote_and, imply, substitute (Iteration.test strongThroughDef allSets n)]
  rfl

def successGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “p z. ∃ d a b c e f g h i j k l m r,
    !(substsGraph ℒₛₑₜ) d ↑diagonalVec z ∧
    !qqAndDef a ↑(Encodable.encode larger) d ∧ !qqAndDef b ↑(Encodable.encode inSet) a ∧
    !qqExsDef c b ∧ !(impGraph ℒₛₑₜ) e ↑(Encodable.encode bound) c ∧ !qqAllDef f e ∧
    !qqAndDef g ↑(Encodable.encode largerClub) d ∧ !qqAndDef h ↑(Encodable.encode inClub) g ∧
    !qqExsDef i h ∧ !(impGraph ℒₛₑₜ) j ↑(Encodable.encode boundClub) i ∧ !qqAllDef k j ∧
    !(impGraph ℒₛₑₜ) l ↑(Encodable.encode club) k ∧ !qqAllDef m l ∧
    !qqAndDef r f m ∧ !qqAndDef p d r”

instance success_defined : 𝚺ᴬ₁-Function₁ (successCode : V → V) via successGraph :=
  .mk fun _ => by simp [successGraph, successCode, Sentence.quote_eq_encode]

def code (n : V) : V :=
  qqAll (imp ℒₛₑₜ ⌜ord⌝ (qqExs (qqAnd ⌜above⌝
    (subst ℒₛₑₜ ↑successVec (successCode (testCode n))))))

theorem code_quote (n : ℕ) : code (n : V) = ⌜stageAssertion n⌝ := by
  rw [code, success_quote]
  simp only [stageAssertion, Sentence.quote_all, Sentence.quote_ex, Sentence.quote_and, imply, substitute (stageSuccessDef n)]
  rfl

def codeGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “p n. ∃ z s a b c d, !plan.resultDef z n ∧ !successGraph s z ∧
    !(substsGraph ℒₛₑₜ) a ↑successVec s ∧ !qqAndDef b ↑(Encodable.encode above) a ∧
    !qqExsDef c b ∧ !(impGraph ℒₛₑₜ) d ↑(Encodable.encode ord) c ∧ !qqAllDef p d”

instance code_defined : 𝚺ᴬ₁-Function₁ (code : V → V) via codeGraph :=
  .mk fun _ => by simp [codeGraph, code, Sentence.quote_eq_encode]

def axiomTest : Reflection.Predicate := .mkSigma “p. ∃ n, !codeGraph p n”

theorem axiomTest_iff (p : V) : Holds axiomTest p ↔ ∃ n : V, p = code n := by
  simp only [Holds, axiomTest, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
  simp

theorem axiomTest_mem (σ : SetTheorySentence) :
    Holds axiomTest (⌜σ⌝ : ℕ) ↔ σ ∈ Set.range stageAssertion := by
  rw [axiomTest_iff, Set.mem_range]
  apply exists_congr
  intro n
  have e := code_quote (V := ℕ) n
  rw [natCast_nat] at e
  rw [e, Sentence.quote_inj_iff, eq_comm]

instance extras : Theory.Presentation (Set.range stageAssertion) 𝚺 1 :=
  present _ axiomTest axiomTest_mem

instance presentation : stageUnion.Presentation 𝚺 1 :=
  Theory.Presentation.add zfc extras

theorem axioms_iff (p : V) : p ∈ stageUnion.axiomClass ↔
    p ∈ (𝗭𝗙𝗖).axiomClass ∨ ∃ n : V, p = code n :=
  (Theory.mem_axiomClass_union (T := 𝗭𝗙𝗖) (U := Set.range stageAssertion)).trans
    (or_congr Iff.rfl ((present_iff _ _ axiomTest_mem p).trans (axiomTest_iff p)))

def reflection := sentence syntaxTests (proofTest stageUnion)

theorem reflection_iff :
    (ℕ↓[ℒₒᵣ] ⊧ reflection) ↔ ArithmeticReflection stageUnion :=
  Reflection.reflection_iff (fun _ h => Or.inl (Or.inl (Or.inl h)))

theorem reflection_piTwo : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 2 reflection := piTwo _ _

end Cardinals.Triples.StageUnion
end
