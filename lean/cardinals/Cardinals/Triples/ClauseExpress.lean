module

public import Cardinals.Triples.ClauseBiconditional

/-!
# Expressing separation as an existential on the old parameters
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

variable {P : V → Prop}

def SubsetAt (P : V → Prop) (u x I y : V) :=
  ∀ j, interp P 1 j y ↔ interp P 1 j x ∧ P ⟪u,1,prepend j I⟫

theorem Compositional.filter_iff (sat : Compositional N P)
    (hu : IsSemiformula ℒₛₑₜ (1 : V) u) (bd : filterCode u+(1+1+1) ≤ N) (j y x I : V) :
    P ⟪filterCode u,1+1+1,prepend j (prepend y (prepend x I))⟫ ↔
      interp P 1 j x ∧ P ⟪u,1,prepend j I⟫ := by
  have high : IsSemiformula ℒₛₑₜ (1+1+1) u := raiseForm hu (le_self_add.trans le_self_add)
  have match0 : Matches 0 (1+1) I (prepend y (prepend x I)) := by
    refine ⟨fun i hi => (not_lt_of_ge zero_le hi).elim,?_⟩
    intro i
    rw [add_zero,← add_assoc,tl_addr,tl_addr]
  have ok : Matches 1 (1+1+1) (prepend j I) (prepend j (prepend y (prepend x I))) := by
    simpa only [zero_add] using match0.cons j
  have pad := sat.padding hu (le_self_add.trans le_self_add)
    (subBudget bd (by simp [filterCode])) ok
  have atom := sat.atoms.rel _ _ _ _ (prepend j (prepend y (prepend x I)))
    (binary_rel (.inr rfl)) (guard_terms (n := (1 : V)) _root_.zero_lt_one)
    (show guard02+(1+1+1) ≤ N from subBudget bd (by simp [filterCode]))
  have tl : zget (prepend j (prepend y (prepend x I))) 2 = x := by
    rw [show (2 : V) = 0+1+1 by norm_num,tl_addr,tl_addr,hd_addr]
  simp only [nth_adjoin_zero,nth_adjoin_one,addrVal,bound_position,hd_addr,tl] at atom
  exact (sat.booleans.conj _ _ _ _ bd (guard_form _root_.zero_lt_one) high).trans
    (and_congr atom pad.symm)

theorem Compositional.check_iff (sat : Compositional N P)
    (hu : IsSemiformula ℒₛₑₜ (1 : V) u) (bd : checkCode u+(1+1+1) ≤ N) (j y x I : V) :
    P ⟪checkCode u,1+1+1,prepend j (prepend y (prepend x I))⟫ ↔
      (interp P 1 j y ↔ interp P 1 j x ∧ P ⟪u,1,prepend j I⟫) := by
  have rel := binary_rel (V := V) (r := 1) (.inr rfl)
  have vec : IsSemitermVec ℒₛₑₜ (2 : V) (1+1+1) ?[qqBvar 0,qqBvar 1] := by simp
  have sf : IsSemiformula ℒₛₑₜ (1+1+1) (probe (1 : V)) := IsSemiformula.rel.mpr ⟨rel,vec⟩
  have l : qqOr (neg ℒₛₑₜ (filterCode u)) (probe 1)+(1+1+1) ≤ N :=
    subBudget bd (by simp [checkCode,equivCode])
  have atom := sat.atoms.rel _ _ _ _ (prepend j (prepend y (prepend x I))) rel vec
    (subBudget l (show probe 1 < _ by simp))
  have tl : zget (prepend j (prepend y (prepend x I))) 1 = y := by
    rw [show (1 : V) = 0+1 by simp,tl_addr,hd_addr]
  simp only [nth_adjoin_zero,nth_adjoin_one,addrVal,bound_position,hd_addr,tl] at atom
  exact (sat.equiv sf (filter_form hu) bd _).trans
    (iff_congr atom (sat.filter_iff hu (filter_bound bd) _ _ _ _))

theorem Compositional.separation_iff (sat : Compositional N P)
    (hu : IsSemiformula ℒₛₑₜ (1 : V) u) (bd : existsCode u+1 ≤ N) (x I : V) :
    P ⟪existsCode u,1,prepend x I⟫ ↔ ∃ y, SubsetAt P u x I y := by
  have sf := check_form hu
  have al : IsSemiformula ℒₛₑₜ (1+1) (qqAll (checkCode u)) := by simpa using sf
  refine (sat.quantifiers.exs _ _ _ bd al).trans (exists_congr fun y => ?_)
  refine (sat.quantifiers.all _ _ _ (bindBudget bd (by simp [existsCode])) sf).trans ?_
  exact forall_congr' fun j => sat.check_iff hu (check_bound bd) j y x I

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
