module

public import Cardinals.Triples.UniformWidthInvariant

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Cardinals.Triples.Reflection Cardinals.Omega
open Cardinals.Triples.UniformOmega
namespace Cardinals.Triples.UniformWidth
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {T : SetTheory} [T.Presentation 𝚺 1]

open Entailment
local notation "U" => Theory.internalize V T
local notation "Frm" => Bootstrapping.Semiformula V ℒₛₑₜ
local notation "bv'" => Bootstrapping.Semiterm.bvar
local notation "fv'" => Bootstrapping.Semiterm.fvar

open scoped Cardinals.Triples.Internal
open Bootstrapping.Arithmetic

open Bounding.HierarchySymbol

set_option maxHeartbeats 1600000 in
theorem term_def (T : SetTheory) [T.Presentation 𝚺 1] :
    𝚷ᴬ_[1+1]-Predicate[V] (GoodTerm T) := by
  unfold Bounding.HierarchySymbol.DefinablePred
  simp only [GoodTerm, rawFrame, reads, atOne, atThree, numAt, numberFormula, Bootstrapping.Semiformula.val_all,
    Bootstrapping.Semiformula.val_imp, Bootstrapping.Semiformula.val_and,
    Bootstrapping.Semiformula.val_substs]
  repeat apply Definable.all
  apply Definable.imp
  all_goals
    refine Definable.of_lt (C := 𝚺ᴬ₁) ?_ (by decide)
    definability

set_option maxHeartbeats 1600000 in
theorem formula_def (T : SetTheory) [T.Presentation 𝚺 1] :
    𝚷ᴬ_[1+1]-Predicate[V] (Good T) := by
  unfold Bounding.HierarchySymbol.DefinablePred
  simp only [Good, rawFrame, reads, atOne, atTwo, numAt, numberFormula, Bootstrapping.Semiformula.val_all,
    Bootstrapping.Semiformula.val_imp, Bootstrapping.Semiformula.val_and,
    Bootstrapping.Semiformula.val_substs]
  repeat apply Definable.all
  apply Definable.imp
  all_goals
    refine Definable.of_lt (C := 𝚺ᴬ₁) ?_ (by decide)
    definability

end Cardinals.Triples.UniformWidth
end
