module

public import Cardinals.Triples.UniformOmegaUnique

/-! Uniform elimination of the two outer existential witnesses. -/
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

def openCode (a x : V) := imp ℒₛₑₜ (free ℒₛₑₜ (numCode x)) (free ℒₛₑₜ a)

def openGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “p a x. ∃ n b c, !numberPlan.resultDef n x ∧ !(freeGraph ℒₛₑₜ) b n ∧
    !(freeGraph ℒₛₑₜ) c a ∧ !(impGraph ℒₛₑₜ) p b c”

instance open_defined : 𝚺ᴬ₁-Function₂ (openCode : V → V → V) via openGraph :=
  .mk fun v => by simp [openGraph, openCode]

def openTest (T : SetTheory) [T.Presentation 𝚺 1] (a : ℕ) : Reflection.Predicate :=
  .mkSigma “x. ∃ p, !openGraph p ↑a x ∧ !(provable T) p”

theorem openTest_iff (a : ℕ) (x : V) :
    Holds (openTest T a) x ↔ Provable T (openCode (a : V) x) := by
  simp only [Holds, openTest, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
  simp

theorem application_free (base : 𝗭 ⊆ T) (A : SetTheorySemisentence 1) (x : V) :
    Provable T (application A x) ↔ Provable T (openCode ⌜A⌝ x) := by
  rw [application_open base, ← number_shift x, ← closed_shift (V := V) A]
  change (U ⊢ (numberFormula x).free 🡒 (⌜A⌝ : Frm 1).free) ↔ _
  rw [TProvable.iff_provable, Bootstrapping.Semiformula.val_imp,
    Bootstrapping.Semiformula.free_val, Bootstrapping.Semiformula.free_val]
  rfl

def assertionIndex := Encodable.encode assertion

theorem tests_open_at (base : 𝗭 ⊆ T) (x : V) :
    Holds (proofTest T) x ↔ Holds (openTest T assertionIndex) x := by
  rw [proofTest_iff, application_free base, openTest_iff, Sentence.quote_eq_encode]
  rfl

theorem tests_open (base : 𝗭 ⊆ T) :
    𝗜𝚺₁ ⊢ ∀¹ ((proofTest T).val 🡘 (openTest T assertionIndex).val) := by
  apply Arithmetic.complete.{0}
  intro M _ _
  simpa [models_iff, Holds, Matrix.constant_eq_singleton] using tests_open_at (V := M) base

/-- Extract the guarded matrix at free variable 0. The numeral test moves
to variable 1, so its argument cannot be captured by the matrix. -/
def matrixImp (a b : V) :=
  imp ℒₛₑₜ (free ℒₛₑₜ (qqAnd ⌜dom0⌝ (direct 1 b)))
    (shift ℒₛₑₜ (openCode a (qqExs b)))

theorem drop_existential (p : Frm 1) (c : Frm 0) :
    (U ⊢ (∃¹ p) 🡒 c) ↔ (U ⊢ p.free 🡒 c.shift) := by
  refine ⟨fun h => ?_, eliminate⟩
  have d := TProof.shift! h
  rw [Bootstrapping.Semiformula.shift_imp, Bootstrapping.Semiformula.shift_exs] at d
  exact C_trans (introduce p.shift (fv' 0)) d

theorem matrix_imp_iff (A : SetTheorySemisentence 1) {b : V}
    (hb : (ℒₒᵣ).IsSemisentence 1 b) :
    Provable T (matrixImp ⌜A⌝ b) ↔
    Provable T (imp ℒₛₑₜ (direct 0 (qqExs b)) (openCode ⌜A⌝ (qqExs b))) := by
  let p : Frm 1 := ⟨qqAnd ⌜dom0⌝ (direct 1 b), by
    simpa using IsSemiformula.and.mpr
      ⟨Sentence.quote_isSemiformul₁ dom0, direct_typed hb.isSemiformula⟩⟩
  let c : Frm 0 := ⟨openCode ⌜A⌝ (qqExs b), by
    rw [Nat.cast_zero, openCode, IsSemiformula.imp]
    exact ⟨(number_closed _).isSemiformula.free, (Sentence.quote_isSemiformul₁ A).free⟩⟩
  have h := (drop_existential (T := T) p c).symm
  rw [TProvable.iff_provable, TProvable.iff_provable,
    Bootstrapping.Semiformula.val_imp, Bootstrapping.Semiformula.free_val] at h
  rw [direct_ex _ hb.isSemiformula.isUFormula, zero_add]
  exact h

theorem matrix_imp_at (base : 𝗭 ⊆ T) {b : V} (hb : (ℒₒᵣ).IsSemisentence 1 b)
    (hd : Holds (directTest T) (qqExs b)) :
    Holds (proofTest T) (qqExs b) ↔ Provable T (matrixImp ⌜assertion⌝ b) := by
  rw [matrix_imp_iff _ hb, proofTest_iff, application_free base]
  rw [directTest_iff] at hd
  let p : Frm 0 := ⟨direct 0 (qqExs b), by
    rw [Nat.cast_zero]
    exact direct_typed (IsSemiformula.exs.mpr (by simpa using hb.isSemiformula))⟩
  let c : Frm 0 := ⟨openCode ⌜assertion⌝ (qqExs b), by
    rw [Nat.cast_zero, openCode, IsSemiformula.imp]
    exact ⟨(number_closed _).isSemiformula.free, (Sentence.quote_isSemiformul₁ assertion).free⟩⟩
  change Provable T c.val ↔ Provable T (p 🡒 c).val
  rw [← tprovable_iff_provable, ← tprovable_iff_provable]
  exact ⟨C_of_conseq, fun h => mdp h (TProvable.iff_provable.mpr hd)⟩

/-- The witness elimination works also under an arbitrary internal sentence
hypothesis, without assuming that the hypothesis is provable. -/
theorem application_under (base : 𝗭 ⊆ T) (A : SetTheorySemisentence 1)
    (x : V) {r : V} (hr : (ℒₛₑₜ).IsSentence r) :
    Provable T (imp ℒₛₑₜ r (application A x)) ↔
      Provable T (imp ℒₛₑₜ r (openCode ⌜A⌝ x)) := by
  let R : Frm 0 := ⟨r, by simpa using hr.isSemiformula⟩
  let P := numberFormula x
  let Q := (⌜A⌝ : Frm 1)
  have hp : P.shift = P := number_shift _
  have hq : Q.shift = Q := closed_shift _
  have hr' : R.shift = R := Bootstrapping.Semiformula.ext hr.shift_eq
  have e : openCode ⌜A⌝ x = (P.free 🡒 Q.free).val := by
    rw [Bootstrapping.Semiformula.val_imp, Bootstrapping.Semiformula.free_val,
      Bootstrapping.Semiformula.free_val]
    rfl
  rw [e]
  change Provable T (R 🡒 ∃¹ (P ⋏ Q)).val ↔ Provable T (R 🡒 P.free 🡒 Q.free).val
  rw [← tprovable_iff_provable, ← tprovable_iff_provable]
  constructor
  · intro h
    refine C_trans h ?_
    rw [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.free, hp, hq]
    exact application_to_free base A x
  · intro h
    have hn : U ⊢ ∃¹ (P ⋏ ⌜dom0⌝) :=
      TProvable.iff_provable.mpr (number_provable base x)
    refine mdp ?_ hn
    apply eliminate
    rw [Bootstrapping.Semiformula.shift_imp, hr', Bootstrapping.Semiformula.shift_exs]
    apply CC_of_CK
    refine C_trans ?_ (introduce _ (fv' 0))
    simp only [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_and,
      Bootstrapping.Semiformula.substs_and, hp, hq] at h ⊢
    exact CK_of_C_of_C (C_trans and₁ and₁)
      (C_trans (CK_of_C_of_C and₂ (C_trans and₁ and₁)) (CK_of_CC h))

theorem matrix_imp_exact (base : 𝗭 ⊆ T) (A : SetTheorySemisentence 1) {b : V}
    (hb : (ℒₒᵣ).IsSemisentence 1 b) :
    Provable T (matrixImp ⌜A⌝ b) ↔
      Provable T (imp ℒₛₑₜ (direct 0 (qqExs b)) (application A (qqExs b))) := by
  rw [matrix_imp_iff _ hb]
  exact (application_under base A _
    (direct_closed (Language.IsSemisentence.exs_iff.mpr (by simpa using hb)))).symm

theorem matrix_imp_quote (base : 𝗭 ⊆ T) (p : Reflection.Prenex) {b : V}
    (e : (code p.val : V) = qqExs b) : Provable T (matrixImp ⌜assertion⌝ b) := by
  have hc := (closed_iff _).mp ((syntax_quotes V).closed p.val)
  rw [e] at hc
  have hb : (ℒₒᵣ).IsSemisentence 1 b := by
    simpa using Language.IsSemisentence.exs_iff.mp hc
  rw [matrix_imp_exact base _ hb, ← e, application_quote, code_quote]
  have d := direct_quote (V := V) p.val
  rw [Nat.cast_zero] at d
  rw [d]
  have h := Axiomatized.weakening base (translates p)
  have hi : Provable T (⌜translation.translate p.val 🡒 applyNumber assertion (code p.val)⌝ : V) :=
    internalize_provability (mdp and₂ h)
  rw [Sentence.quote_eq, LCWQIsoGödelQuote.imply] at hi
  exact hi

end Cardinals.Triples.UniformOmega
end
