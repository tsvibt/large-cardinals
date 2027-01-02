module

public import Cardinals.Triples.UniformOmegaApply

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

open scoped Cardinals.Triples.Internal

/-- The assignment for the original matrix, prior to adding the two
operand variables. It is the arithmetic vector y ∷ 0, not a set tuple. -/
def evalGraph : SetTheorySemisentence 3 :=
  translation.translate “r y t. ∃ e, !adjoinDef e y 0 ∧ !termValGraph r e t”

def validTerm : SetTheorySemisentence 1 := translation.translate (isUTerm ℒₒᵣ).sigma.val

def evalOperand (i j : V) : Frm 1 :=
  (⌜evalGraph⌝ : Frm 3).subst ![bv' 0, fv' i, fv' j]

@[simp] theorem shift_evalOperand (i j : V) :
    (evalOperand i j).shift = evalOperand (i+1) (j+1) := by
  simp [evalOperand, Bootstrapping.Semiformula.shift_substs, closed_shift]

theorem evalGraph_iff (W : World) (r y t : W.N) :
    (W.carrier ⊧/![r.val,y.val,t.val] evalGraph) ↔ r = termVal ?[y] t := by
  unfold evalGraph
  have h := DirectTranslation.Model.evalb_translate_iff (π := translation)
    (φ := (“r y t. ∃ e, !adjoinDef e y 0 ∧ !termValGraph r e t” : ArithmeticSemisentence 3))
    (e := ![r,y,t])
  rw [Triples.Internal.same] at h
  simpa [Matrix.comp_vecCons', Matrix.constant_eq_singleton] using h

theorem validTerm_iff (W : World) (t : W.N) :
    (W.carrier ⊧/![t.val] validTerm) ↔ IsUTerm ℒₒᵣ t := by
  have h := DirectTranslation.Model.evalb_singleton_translate_iff
    (π := translation) (φ := (isUTerm ℒₒᵣ).sigma.val) (x := t)
  rw [Triples.Internal.same] at h
  simpa [validTerm] using h

/-- Slot 0 is the input, slot 1 the code and slot 2 the output.
The guard on the output is exactly the guard in the compiler premises. -/
def Agrees (T : SetTheory) [T.Presentation 𝚺 1] (t : V) (A : Frm 2) :=
  Provable T (((atOne dom0 0 ⋏ (numAt t 1 ⋏ atOne dom0 (1+1))) 🡒
    (atOne validTerm 1 ⋏ (A.subst ![fv' (1+1), fv' 0] 🡘 atThree evalGraph (1+1) 0 1)))).val

variable {t : V} {A : Bootstrapping.Semiformula V ℒₛₑₜ 2}

theorem Agrees.use (d : Agrees T t A) (ha : A.shift = A) (i j k : V) :
    U ⊢ (atOne dom0 i ⋏ (numAt t j ⋏ atOne dom0 k)) 🡒
      (atOne validTerm j ⋏ (A.subst ![fv' k, fv' i] 🡘 atThree evalGraph k i j)) := by
  have h : U ⊢ ∀¹ ∀¹ ∀¹ ((((⌜dom0⌝ : Frm 1).subst ![bv' 0] ⋏
      ((numberFormula t).subst ![bv' 1] ⋏ (⌜dom0⌝ : Frm 1).subst ![bv' 2]))) 🡒
      ((⌜validTerm⌝ : Frm 1).subst ![bv' 1] ⋏ (A.subst ![bv' 2,bv' 0] 🡘
        (⌜evalGraph⌝ : Frm 3).subst ![bv' 2,bv' 0,bv' 1]))) := by
    apply TProof.all₂!
    simp only [Bootstrapping.Semiformula.shift_all, Bootstrapping.Semiformula.substs_all]
    apply TProof.all!
    rw [Agrees, ← tprovable_iff_provable] at d
    simpa [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs,
      Bootstrapping.Semiformula.substs_substs, SemitermVec.q, number_shift, closed_shift,
      numAt, atOne, atThree, Matrix.vecHead, Matrix.vecTail, ha, LogicalConnective.iff] using d
  simpa [numAt, atOne, atThree, Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead, Matrix.vecTail, LogicalConnective.iff] using
      TProof.specialize₃! h (fv' i) (fv' j) (fv' k)

theorem Agrees.valid (d : Agrees T t A) (ha : A.shift = A) {C : Frm 0} {i j : V}
    (hy : U ⊢ C 🡒 atOne dom0 i) (ht : U ⊢ C 🡒 numAt t j) :
    U ⊢ C 🡒 atOne validTerm j :=
  C_trans (CK_of_C_of_C hy (CK_of_C_of_C ht hy)) (C_trans (d.use ha i j i) and₁)

theorem Agrees.replace (d : Agrees T t A) (ha : A.shift = A) {C : Frm 0} {i j : V}
    (hy : U ⊢ C 🡒 atOne dom0 i) (ht : U ⊢ C 🡒 numAt t j) (k : V) :
    U ⊢ C.shift.shift 🡒 atOne dom0 k 🡒
      (atVar (operand A i).shift.shift k 🡘 atVar (evalOperand i j).shift.shift k) := by
  have h := TProof.shift! (TProof.shift! (CK_of_C_of_C hy ht))
  simp only [Bootstrapping.Semiformula.shift_imp, Bootstrapping.Semiformula.shift_and,
    shift_one, shift_numAt] at h
  apply CC_of_CK
  simp only [shift_operand, shift_evalOperand, ha]
  simp [atVar, operand, evalOperand, Bootstrapping.Semiformula.substs_substs]
  exact C_trans (CK_of_C_of_C (C_trans and₁ (C_trans h and₁))
    (CK_of_C_of_C (C_trans and₁ (C_trans h and₂)) and₂))
    (C_trans (d.use ha _ _ k) and₂)

end Cardinals.Triples.UniformOmega
end
