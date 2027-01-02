module

public import Cardinals.Triples.UniformOmegaCalc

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

theorem computes_add (base : 𝗭 ⊆ T) (x y : V) :
    Computes (operation .add) x y (x+y) T := by
  induction x using ISigma1.sigma1_succ_induction
  · simp only [Computes, numAt, Bootstrapping.Semiformula.val_imp,
      Bootstrapping.Semiformula.val_and, Bootstrapping.Semiformula.val_substs, numberFormula]
    definability
  case zero =>
    rw [zero_add, Computes, ← tprovable_iff_provable, numAt_zero]
    exact C_trans (CK_of_C_of_C and₁ (C_trans and₂ (CK_of_CC (numAt_unique base _ _ _))))
      (initAdd base _ _ _)
  case succ x ih =>
    rw [add_right_comm, Computes, ← tprovable_iff_provable]
    refine withPred x 0 and₁ ?_
    simp only [Bootstrapping.Semiformula.shift_and, shift_numAt, shift_three]
    refine withPred (x+y) _ (C_trans and₁ (C_trans and₂ and₂)) ?_
    simp only [Bootstrapping.Semiformula.shift_and, shift_numAt, shift_three, shift_two]
    refine C_trans ?_ (stepAdd base (0+1) 0 _ _ _)
    have hp := numAt_mem base x ((0 : V)+1)
    refine CK_of_C_of_C (C_trans (C_trans and₁ (C_trans and₂ and₁)) hp)
      (CK_of_C_of_C (C_trans and₁ (C_trans and₂ and₂))
        (CK_of_C_of_C ?_ (C_trans and₂ and₂)))
    exact ih.use (C_trans and₁ (C_trans and₂ and₁))
      (C_trans and₁ (C_trans and₁ (C_trans and₂ and₁))) (C_trans and₂ and₁)

theorem computes_mul (base : 𝗭 ⊆ T) (x y : V) :
    Computes (operation .mul) x y (x*y) T := by
  induction x using ISigma1.sigma1_succ_induction
  · simp only [Computes, numAt, Bootstrapping.Semiformula.val_imp,
      Bootstrapping.Semiformula.val_and, Bootstrapping.Semiformula.val_substs, numberFormula]
    definability
  case zero =>
    rw [zero_mul, Computes, ← tprovable_iff_provable, numAt_zero, numAt_zero]
    exact C_trans (CK_of_C_of_C and₁ (C_trans and₂ and₂)) (initMul base _ _ _)
  case succ x ih =>
    rw [add_mul, one_mul, Computes, ← tprovable_iff_provable]
    refine withPred x 0 and₁ ?_
    simp only [Bootstrapping.Semiformula.shift_and, shift_numAt, shift_three]
    apply withNumber base (x*y)
    simp only [Bootstrapping.Semiformula.shift_and, shift_numAt, shift_three, shift_two]
    refine C_trans ?_ (stepMul base (0+1) 0 _ _ _)
    have hp := numAt_mem base x ((0 : V)+1)
    refine CK_of_C_of_C (C_trans (C_trans and₁ (C_trans and₂ and₁)) hp)
      (CK_of_C_of_C (C_trans and₁ (C_trans and₂ and₂)) (CK_of_C_of_C ?_ ?_))
    · exact ih.use (C_trans and₁ (C_trans and₂ and₁))
        (C_trans and₁ (C_trans and₁ (C_trans and₂ and₁))) and₂
    · exact (computes_add base (x*y) y).use and₂
        (C_trans and₁ (C_trans and₁ (C_trans and₂ and₁)))
        (C_trans and₁ (C_trans and₁ (C_trans and₂ and₂)))

end Cardinals.Triples.UniformOmega
end
