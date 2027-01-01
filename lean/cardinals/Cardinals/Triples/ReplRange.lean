module

public import Cardinals.Triples.ReplUnique

/-!
# Reading the range and implication in the actual Replacement axiom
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

namespace Profile.Matrix

variable {Dom : V → Prop}
variable {E : V → V → Prop} {S : V → V → V → Prop} {J : V}
variable {t : V}

open Cardinals.Triples.Reflection FFL.FirstOrder.SetTheory

def Output (E : V → V → Prop) (S : V → V → V → Prop) (t I X y : V)
    (Dom : V → Prop := Good E) :=
  ∃ x, Dom x ∧ Member E x X ∧ Graph S t I x y

def HasImage (E : V → V → Prop) (S : V → V → V → Prop) (t I X : V)
    (Dom : V → Prop := Good E) :=
  ∃ Y, Dom Y ∧ ∀ y, Dom y → (Member E y Y ↔ Output E S t I X y Dom)

local notation "three" => (0+1+1+1 : V)

theorem last4 : (3 : V) < three + 1 := by
  rw [show three = 3 by norm_num]
  exact lt_add_one _

theorem input_form (sf : IsSemiformula ℒₛₑₜ 2 t) :
    IsSemiformula ℒₛₑₜ (three+1) (hasInput t) := by
  have u := small0.trans (lt_add_one three)
  exact IsSemiformula.and.mpr ⟨edge_form u last4,sf.subst (terms_at u (small1.trans (lt_add_one three)))⟩

theorem range_test_form (sf : IsSemiformula ℒₛₑₜ 2 t) :
    IsSemiformula ℒₛₑₜ three (rangeTest t) :=
  equiv_form (edge_form small0 small1) (IsSemiformula.exs.mpr (input_form sf))

theorem range_form (sf : IsSemiformula ℒₛₑₜ 2 t) :
    IsSemiformula ℒₛₑₜ 0 (rangeCode t) :=
  IsSemiformula.all.mpr (IsSemiformula.exs.mpr (IsSemiformula.all.mpr (range_test_form sf)))

theorem Truth.input_iff (sat : Truth N E S Dom) (sf : IsSemiformula ℒₛₑₜ 2 t)
    (a : t+2 ≤ N) (b : hasInput t+(three+1) ≤ N) (x y Y X I : V) :
    S (hasInput t) (three+1) (prepend x (prepend y (prepend Y (prepend X I)))) ↔
      Member E x X ∧ Graph S t I x y := by
  have u := small0.trans (lt_add_one three)
  have v := small1.trans (lt_add_one three)
  have ft : IsSemiformula ℒₛₑₜ (three+1) (atArgs t 0 1) := sf.subst (terms_at u v)
  have free (j : V) :
      zget (prepend x (prepend y (prepend Y (prepend X I)))) (j+(three+1)) = zget I j := by
    simp only [← add_assoc,add_zero,tl_addr]
  unfold hasInput at b ⊢
  rw [sat.conj _ _ _ _ b (edge_form u last4) ft,
    sat.edge u last4 (subBudget b (by simp)),sat.atArgs_iff sf a u v (subBudget b (by simp)) free,
    hd_addr,addr3,addr1]
  rfl

theorem Truth.range_test_iff (sat : Truth N E S Dom) (sf : IsSemiformula ℒₛₑₜ 2 t)
    (a : t+2 ≤ N) (b : rangeTest t+three ≤ N) (y Y X I : V) :
    S (rangeTest t) three (prepend y (prepend Y (prepend X I))) ↔
      (Member E y Y ↔ Output E S t I X y Dom) := by
  have l : qqOr (neg ℒₛₑₜ (edgeAt 0 1)) (qqExs (hasInput t))+three ≤ N :=
    subBudget b (by simp [rangeTest,equivCode])
  have r : qqOr (neg ℒₛₑₜ (qqExs (hasInput t))) (edgeAt 0 1)+three ≤ N :=
    subBudget b (by simp [rangeTest,equivCode])
  have e : qqExs (hasInput t)+three ≤ N := subBudget l (by simp)
  unfold rangeTest at b ⊢
  rw [sat.equiv (edge_form small0 small1) (IsSemiformula.exs.mpr (input_form sf)) b,
    sat.edge small0 small1 (subBudget r (by simp)),hd_addr,addr1,sat.exs _ _ _ e (input_form sf)]
  exact iff_congr Iff.rfl (exists_congr fun x => and_congr Iff.rfl
    (sat.input_iff sf a (bindBudget e (by simp)) x y Y X I))

theorem Truth.range_iff (sat : Truth N E S Dom) (sf : IsSemiformula ℒₛₑₜ 2 t)
    (a : t+2 ≤ N) (b : rangeCode t+0 ≤ N) (I : V) :
    S (rangeCode t) 0 I ↔ ∀ X, Dom X → HasImage E S t I X Dom := by
  have u := range_test_form sf
  have v := IsSemiformula.all.mpr u
  unfold rangeCode at b ⊢
  have d : qqExs (qqAll (rangeTest t))+(0+1) ≤ N := bindBudget b (by simp)
  have e : qqAll (rangeTest t)+(0+1+1) ≤ N := bindBudget d (by simp)
  rw [sat.all _ _ _ b (IsSemiformula.exs.mpr v)]
  refine forall_congr' fun X => forall_congr' fun _ => ?_
  rw [sat.exs _ _ _ d v]
  refine exists_congr fun Y => and_congr Iff.rfl ?_
  rw [sat.all _ _ _ e u]
  exact forall_congr' fun y => forall_congr' fun _ =>
    sat.range_test_iff sf a (bindBudget e (by simp)) y Y X I

theorem Truth.replacement_iff (sat : Truth N E S Dom) (sf : IsSemiformula ℒₛₑₜ 2 t)
    (a : t+2 ≤ N) (f : flipArgs t+2 ≤ N) (d : atArgs (flipArgs t) 0 2+(2+1) ≤ N)
    (u : uniqueCode t+0 ≤ N) (b : replCode t+0 ≤ N) (I : V) :
    S (replCode t) 0 I ↔ (IsFunction E S t I Dom → ∀ X, Dom X → HasImage E S t I X Dom) := by
  rw [replacement_eq] at b ⊢
  rw [sat.implies (unique_form sf) (range_form sf) u b,
    sat.unique_iff sf a f d u,sat.range_iff sf a (subBudget b (by simp [imp]))]

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
