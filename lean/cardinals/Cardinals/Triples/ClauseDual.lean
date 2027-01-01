module

public import Cardinals.Triples.ClauseResult

/-!
# Negation for internal formula codes inside the budget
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

theorem subBudget (bd : c+n ≤ N) (lt : u < c) : u+n ≤ N :=
  (add_le_add lt.le le_rfl).trans bd

theorem bindBudget (bd : c+n ≤ N) (lt : u < c) : u+(n+1) ≤ N := by
  rw [add_comm n,← add_assoc]
  exact (add_le_add (lt_iff_succ_le.mp lt) le_rfl).trans bd

theorem Compositional.dual (sat : Compositional N P) (sf : IsSemiformula ℒₛₑₜ n c)
    (bd : c+n ≤ N) (db : neg ℒₛₑₜ c+n ≤ N) (I : V) :
    P ⟪neg ℒₛₑₜ c,n,I⟫ ↔ ¬P ⟪c,n,I⟫ := by
  let Q := fun u : V => ∀ m J, IsSemiformula ℒₛₑₜ m u → u+m ≤ N → neg ℒₛₑₜ u+m ≤ N →
    (P ⟪neg ℒₛₑₜ u,m,J⟫ ↔ ¬P ⟪u,m,J⟫)
  have d : ℒₒᵣ-predicate Q := by
    have := sat.defined
    have := sf_def (M := V) ℒₛₑₜ
    have dn : ℒₒᵣ-function₁[V] (neg ℒₛₑₜ) :=
      FFL.FirstOrder.Defined.to_definable ⟨(neg.defined (L := ℒₛₑₜ) (V := V)).df⟩
    unfold Q
    definability
  refine Selection.strong d ?_ c n I sf bd db
  intro q ih m J hq a b
  rcases IsSemiformula.case_iff.mp hq with
    (⟨k,R,v,hr,hv,rfl⟩ | ⟨k,R,v,hr,hv,rfl⟩ | rfl | rfl |
     ⟨u,v,hu,hv,rfl⟩ | ⟨u,v,hu,hv,rfl⟩ | ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩)
  · rw [neg_rel hr hv.isUTerm] at b ⊢
    rw [sat.atoms.nrel _ _ _ _ _ hr hv b,sat.atoms.rel _ _ _ _ _ hr hv a]
  · rw [neg_nrel hr hv.isUTerm] at b ⊢
    rw [sat.atoms.rel _ _ _ _ _ hr hv b,sat.atoms.nrel _ _ _ _ _ hr hv a,not_not]
  · rw [neg_verum] at b ⊢
    exact iff_of_false (sat.booleans.bot _ _ b) (not_not.mpr (sat.booleans.top _ _ a))
  · rw [neg_falsum] at b ⊢
    exact iff_of_true (sat.booleans.top _ _ b) (sat.booleans.bot _ _ a)
  · rw [neg_and hu.isUFormula hv.isUFormula] at b ⊢
    rw [sat.booleans.disj _ _ _ _ b hu.neg hv.neg,sat.booleans.conj _ _ _ _ a hu hv,
      ih u (by simp) m J hu (subBudget a (by simp)) (subBudget b (by simp)),
      ih v (by simp) m J hv (subBudget a (by simp)) (subBudget b (by simp)),not_and_or]
  · rw [neg_or hu.isUFormula hv.isUFormula] at b ⊢
    rw [sat.booleans.conj _ _ _ _ b hu.neg hv.neg,sat.booleans.disj _ _ _ _ a hu hv,
      ih u (by simp) m J hu (subBudget a (by simp)) (subBudget b (by simp)),
      ih v (by simp) m J hv (subBudget a (by simp)) (subBudget b (by simp)),not_or]
  · rw [neg_all hu.isUFormula] at b ⊢
    rw [sat.quantifiers.exs _ _ _ b hu.neg,sat.quantifiers.all _ _ _ a hu,not_forall]
    exact exists_congr fun j => ih u (by simp) _ _ hu (bindBudget a (by simp)) (bindBudget b (by simp))
  rw [neg_ex hu.isUFormula] at b ⊢
  rw [sat.quantifiers.all _ _ _ b hu.neg,sat.quantifiers.exs _ _ _ a hu,not_exists]
  exact forall_congr' fun j => ih u (by simp) _ _ hu (bindBudget a (by simp)) (bindBudget b (by simp))

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
