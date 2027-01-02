module

public import Cardinals.Triples.UniformOmegaCodes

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

/-- The internal pair of universal binders, after fixing the parameters
of an application. A and B still have their output slot open. -/
def call (A B : Frm 1) (R : Frm 2) : Frm 0 :=
  ∀¹ ∀¹ ((((⌜dom0⌝ : Frm 1).subst ![bv' 0] ⋏ A.subst ![bv' 0]) ⋏
    (((⌜dom0⌝ : Frm 1).subst ![bv' 1] ⋏ B.subst ![bv' 1]) ⋏ ⊤)) 🡒 R)

def operand (A : Frm 2) (i : V) : Frm 1 := A.subst ![bv' 0, fv' i]

def applyOp (P : SetTheorySemisentence 3) (k : V) : Frm 2 :=
  (⌜P⌝ : Frm 3).subst ![bv' 0, bv' 1, fv' k]

@[simp] theorem shift_operand (A : Frm 2) (i : V) :
    (operand A i).shift = operand A.shift (i+1) := by
  simp [operand, Bootstrapping.Semiformula.shift_substs]

@[simp] theorem shift_applyOp (P : SetTheorySemisentence 3) (k : V) :
    (applyOp P k).shift = applyOp P (k+1) := by
  simp [applyOp, Bootstrapping.Semiformula.shift_substs, closed_shift]

@[simp] theorem shift_call (A B : Frm 1) (R : Frm 2) :
    (call A B R).shift = call A.shift B.shift R.shift := by
  simp [call, Bootstrapping.Semiformula.shift_substs, closed_shift]

theorem forall_pair {C : Frm 0} {P : Frm 2}
    (h : U ⊢ C.shift.shift 🡒 P.shift.shift.subst ![fv' 0, fv' 1]) :
    U ⊢ C 🡒 ∀¹ ∀¹ P := by
  apply Nonempty.map (fun d => TProof.generalizeAux d)
  simp only [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_all,
    Bootstrapping.Semiformula.substs_all]
  apply Nonempty.map (fun d => TProof.generalizeAux d)
  simpa [Bootstrapping.Semiformula.free, SemitermVec.q,
    Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiformula.substs_substs] using! h

theorem use_pair (P : Frm 2) (i j : V) :
    U ⊢ (∀¹ ∀¹ P) 🡒 P.subst ![fv' i, fv' j] := by
  have h : U ⊢ (∀¹ ∀¹ P) 🡒 ∀¹ P.subst (SemitermVec.q ![fv' j]) := by
    have d : U ⊢ (∀¹ ∀¹ P) 🡒 (∀¹ P).subst ![fv' j] :=
      Nonempty.map (fun p => TProof.specializeWithCtxAux p (fv' j)) (show U ⊢ (∀¹ ∀¹ P) 🡒 ∀¹ ∀¹ P from C_id)
    simpa using d
  have d := Nonempty.map (fun p => TProof.specializeWithCtxAux p (fv' i)) h
  simpa [SemitermVec.q, Bootstrapping.Semiformula.substs_substs] using! d

variable {A B A' B' : Bootstrapping.Semiformula V ℒₛₑₜ 1} {R : Bootstrapping.Semiformula V ℒₛₑₜ 2} {C : Bootstrapping.Semiformula V ℒₛₑₜ 0}

def atVar (P : Frm 1) (i : V) : Frm 0 := P.subst ![fv' i]

theorem open_call (A B : Frm 1) (R : Frm 2) :
    U ⊢ call A B R 🡒 ((atOne dom0 0 ⋏ atVar A 0) ⋏
      ((atOne dom0 1 ⋏ atVar B 1) ⋏ ⊤)) 🡒 R.subst ![fv' 0, fv' 1] := by
  unfold call
  refine C_trans (use_pair _ 0 1) ?_
  simp [Bootstrapping.Semiformula.substs_substs, atOne, atVar]

theorem call_mono
    (ha : U ⊢ C.shift.shift 🡒 (atOne dom0 0 ⋏ atVar A'.shift.shift 0) 🡒 atVar A.shift.shift 0)
    (hb : U ⊢ C.shift.shift 🡒 (atOne dom0 1 ⋏ atVar B'.shift.shift 1) 🡒 atVar B.shift.shift 1) :
    U ⊢ C 🡒 (call A B R) 🡒 (call A' B' R) := by
  apply CC_of_CK
  unfold call
  apply forall_pair
  simp only [Bootstrapping.Semiformula.shift_and, Bootstrapping.Semiformula.shift_all,
    Bootstrapping.Semiformula.shift_imp, Bootstrapping.Semiformula.shift_substs,
    Bootstrapping.Semiformula.shift_verum, closed_shift]
  simp [Bootstrapping.Semiformula.substs_substs]
  apply CC_of_CK
  refine C_trans (CK_of_C_of_C (C_trans (C_trans and₁ and₂)
    (open_call A.shift.shift B.shift.shift R.shift.shift)) ?_) (CK_of_CC C_id)
  exact CK_of_C_of_C
    (CK_of_C_of_C (C_trans and₂ (C_trans and₁ and₁))
      (C_trans (CK_of_C_of_C (C_trans and₁ and₁) (C_trans and₂ and₁)) (CK_of_CC ha)))
    (CK_of_C_of_C (CK_of_C_of_C (C_trans and₂ (C_trans and₂ (C_trans and₁ and₁)))
      (C_trans (CK_of_C_of_C (C_trans and₁ and₁) (C_trans and₂ (C_trans and₂ and₁)))
        (CK_of_CC hb))) (C_trans and₂ (C_trans and₂ and₂)))

theorem call_congr
    (ha : U ⊢ C.shift.shift 🡒 atOne dom0 0 🡒 (atVar A.shift.shift 0 🡘 atVar A'.shift.shift 0))
    (hb : U ⊢ C.shift.shift 🡒 atOne dom0 1 🡒 (atVar B.shift.shift 1 🡘 atVar B'.shift.shift 1)) :
    U ⊢ C 🡒 ((call A B R) 🡘 (call A' B' R)) := by
  apply CK_of_C_of_C
  · apply call_mono
    · apply CC_of_CK
      exact C_trans (CK_of_C_of_C (C_trans (CK_of_C_of_C and₁ (C_trans and₂ and₁))
        (C_trans (CK_of_CC ha) and₂)) (C_trans and₂ and₂)) (CK_of_CC C_id)
    · apply CC_of_CK
      exact C_trans (CK_of_C_of_C (C_trans (CK_of_C_of_C and₁ (C_trans and₂ and₁))
        (C_trans (CK_of_CC hb) and₂)) (C_trans and₂ and₂)) (CK_of_CC C_id)
  · apply call_mono
    · apply CC_of_CK
      exact C_trans (CK_of_C_of_C (C_trans (CK_of_C_of_C and₁ (C_trans and₂ and₁))
        (C_trans (CK_of_CC ha) and₁)) (C_trans and₂ and₂)) (CK_of_CC C_id)
    · apply CC_of_CK
      exact C_trans (CK_of_C_of_C (C_trans (CK_of_C_of_C and₁ (C_trans and₂ and₁))
        (C_trans (CK_of_CC hb) and₁)) (C_trans and₂ and₂)) (CK_of_CC C_id)

end Cardinals.Triples.UniformOmega
end
