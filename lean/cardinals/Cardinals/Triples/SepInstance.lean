module

public import Cardinals.Triples.SepBody

/-!
# Validity of the exact open Separation instance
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

open Cardinals.Triples.Reflection

theorem Truth.condition_iff (sat : Truth N E S Dom) (sf : IsSemiformula ℒₛₑₜ 1 t)
    (bd : t+1 ≤ N) (b : condition t+(0+1+1+1) ≤ N) (i y x I : V) :
    S (condition t) (0+1+1+1) (prepend i (prepend y (prepend x I))) ↔
      (Member E i y ↔ Member E i x ∧ S t 1 (prepend i I)) := by
  let n : V := 0+1+1+1
  let v := qqAnd (edgeAt 0 2) (placed t)
  have l : qqOr (neg ℒₛₑₜ (edgeAt 0 1)) v+n ≤ N :=
    subBudget b (by simp [condition,equivCode,v])
  have r : qqOr (neg ℒₛₑₜ v) (edgeAt 0 1)+n ≤ N :=
    subBudget b (by simp [condition,equivCode,v])
  have a : qqAnd (edgeAt 0 2) (placed t)+n ≤ N := subBudget l (by simp [v])
  have f := edge_form small0 (small2 (V := V))
  unfold condition
  rw [sat.equiv (edge_form small0 small1) (IsSemiformula.and.mpr ⟨f,placed_form sf⟩) b,
    sat.conj _ _ _ _ a f (placed_form sf),
    sat.edge small0 small1 (subBudget r (by simp)),
    sat.edge small0 small2 (subBudget a (by simp)),
    sat.placed_iff sf bd (subBudget a (by simp)),hd_addr,addr1,addr2]

theorem Model.body (A : Model N E S) (sf : IsSemiformula ℒₛₑₜ 1 t)
    (bd : t+1 ≤ N) (b : sepCode t+0 ≤ N) (I : V) : S (sepCode t) 0 I := by
  rw [sep_eq] at b ⊢
  have f := condition_form sf
  have g := IsSemiformula.all.mpr f
  have d : qqExs (qqAll (condition t))+(0+1) ≤ N := bindBudget b (by simp)
  have e : qqAll (condition t)+(0+1+1) ≤ N := bindBudget d (by simp)
  apply (A.truth.all _ _ _ b (IsSemiformula.exs.mpr g)).mpr
  intro x hx
  obtain ⟨y,hy,mem⟩ := A.separation t sf bd I x hx
  refine (A.truth.exs _ _ _ d g).mpr ⟨y,hy,(A.truth.all _ _ _ e f).mpr ?_⟩
  intro i _
  exact (A.truth.condition_iff sf bd (bindBudget e (by simp)) i y x I).mpr (mem i)

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
