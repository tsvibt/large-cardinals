module

public import Cardinals.Triples.UniformOmegaOpen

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

/-! All the arguments below are *indices*, including the index naming the
syntax. The two slots in the open matrix can thus move together past an
arbitrary finite string of local witnesses. -/

def numAt (x i : V) : Frm 0 := (numberFormula x).subst ![fv' i]

def atOne (P : SetTheorySemisentence 1) (i : V) : Frm 0 :=
  (⌜P⌝ : Frm 1).subst ![fv' i]

def atTwo (P : SetTheorySemisentence 2) (i j : V) : Frm 0 :=
  (⌜P⌝ : Frm 2).subst ![fv' i, fv' j]

def atThree (P : SetTheorySemisentence 3) (i j k : V) : Frm 0 :=
  (⌜P⌝ : Frm 3).subst ![fv' i, fv' j, fv' k]

@[simp] theorem shift_numAt (x i : V) : (numAt x i).shift = numAt x (i+1) := by
  simp [numAt, Bootstrapping.Semiformula.shift_substs, number_shift]

@[simp] theorem shift_one (P : SetTheorySemisentence 1) (i : V) :
    (atOne P i).shift = atOne P (i+1) := by
  simp [atOne, Bootstrapping.Semiformula.shift_substs, closed_shift]

@[simp] theorem shift_two (P : SetTheorySemisentence 2) (i j : V) :
    (atTwo P i j).shift = atTwo P (i+1) (j+1) := by
  simp [atTwo, Bootstrapping.Semiformula.shift_substs, closed_shift]

@[simp] theorem shift_three (P : SetTheorySemisentence 3) (i j k : V) :
    (atThree P i j k).shift = atThree P (i+1) (j+1) (k+1) := by
  simp [atThree, Bootstrapping.Semiformula.shift_substs, closed_shift]

theorem numAt_zero (i : V) : numAt 0 i = atOne isEmpty i := by
  have e : numberFormula (0 : V) = ⌜isEmpty⌝ := by
    apply Bootstrapping.Semiformula.ext
    change numCode (0 : V) = _
    rw [← Nat.cast_zero, numCode_quote]
    rfl
  rw [numAt, e, atOne]

theorem numAt_mem (base : 𝗭 ⊆ T) (x i : V) : U ⊢ numAt x i 🡒 atOne dom0 i := by
  have d := (application_open base dom0 x).mp (number_provable base x)
  have a : U ⊢ ∀¹ (numberFormula x 🡒 (⌜dom0⌝ : Frm 1)) := by
    apply TProof.all!
    simpa [Bootstrapping.Semiformula.free, number_shift, closed_shift] using d
  simpa [numAt, atOne] using TProof.specialize! a (fv' i)

theorem numAt_unique (base : 𝗭 ⊆ T) (x i j : V) :
    U ⊢ numAt x i 🡒 numAt x j 🡒 atTwo same i j := by
  have a : U ⊢ ∀¹ ∀¹ ((numberFormula x).subst ![bv' 0] 🡒
      (numberFormula x).subst ![bv' 1] 🡒 (⌜same⌝ : Frm 2)) := by
    apply TProof.all₂!
    simpa [functional, Bootstrapping.Semiformula.shift_substs,
      Bootstrapping.Semiformula.substs_substs, number_shift, closed_shift] using
      number_functional base x
  simpa [numAt, atTwo, Bootstrapping.Semiformula.substs_substs] using
    TProof.specialize₂! a (fv' i) (fv' j)

theorem withNumber (base : 𝗭 ⊆ T) (x : V) {C R : Frm 0}
    (d : U ⊢ C.shift ⋏ numAt x 0 🡒 R.shift) : U ⊢ C 🡒 R := by
  have hn : U ⊢ ∃¹ (numberFormula x ⋏ ⌜dom0⌝) :=
    TProvable.iff_provable.mpr (number_provable base x)
  refine mdp ?_ hn
  apply eliminate
  rw [Bootstrapping.Semiformula.shift_imp]
  apply C_swap
  apply CC_of_CK
  refine C_trans (CK_of_C_of_C and₁ (C_trans and₂ ?_)) d
  simp only [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_and,
    Bootstrapping.Semiformula.substs_and, number_shift]
  exact and₁

theorem withPred (x i : V) {C R : Frm 0} (h : U ⊢ C 🡒 numAt (x+1) i)
    (d : U ⊢ C.shift ⋏ (numAt x 0 ⋏ atTwo increment 0 (i+1)) 🡒 R.shift) :
    U ⊢ C 🡒 R := by
  refine C_trans (CK_of_C_of_C h C_id) ?_
  apply CK_of_CC
  have e : numberFormula (x+1) = nextGraph (numberFormula x) ⌜increment⌝ :=
    Bootstrapping.Semiformula.ext (next_val x).symm
  rw [numAt, e, nextGraph, Bootstrapping.Semiformula.substs_ex]
  apply eliminate
  rw [Bootstrapping.Semiformula.shift_imp]
  apply C_swap
  apply CC_of_CK
  simpa [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs,
    Bootstrapping.Semiformula.substs_substs, number_shift, closed_shift, SemitermVec.q,
    numAt, atTwo] using d

end Cardinals.Triples.UniformOmega
end
