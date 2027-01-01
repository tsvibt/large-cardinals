module

public import Cardinals.Triples.SepSubstitution

/-!
# Negation and the biconditional on the good names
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

theorem Truth.dual (sat : Truth N E S Dom) (sf : IsSemiformula ℒₛₑₜ n c)
    (bd : c+n ≤ N) (db : neg ℒₛₑₜ c+n ≤ N) (I : V) :
    S (neg ℒₛₑₜ c) n I ↔ ¬S c n I := by
  let Q := fun u : V => ∀ m J, IsSemiformula ℒₛₑₜ m u → u+m ≤ N → neg ℒₛₑₜ u+m ≤ N →
    (S (neg ℒₛₑₜ u) m J ↔ ¬S u m J)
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
    rw [sat.nrel _ _ _ _ _ hr hv b,sat.rel _ _ _ _ _ hr hv a]
  · rw [neg_nrel hr hv.isUTerm] at b ⊢
    rw [sat.rel _ _ _ _ _ hr hv b,sat.nrel _ _ _ _ _ hr hv a,not_not]
  · rw [neg_verum] at b ⊢
    exact iff_of_false (sat.bot _ _ b) (not_not.mpr (sat.top _ _ a))
  · rw [neg_falsum] at b ⊢
    exact iff_of_true (sat.top _ _ b) (sat.bot _ _ a)
  · rw [neg_and hu.isUFormula hv.isUFormula] at b ⊢
    rw [sat.disj _ _ _ _ b hu.neg hv.neg,sat.conj _ _ _ _ a hu hv,
      ih u (by simp) m J hu (subBudget a (by simp)) (subBudget b (by simp)),
      ih v (by simp) m J hv (subBudget a (by simp)) (subBudget b (by simp)),not_and_or]
  · rw [neg_or hu.isUFormula hv.isUFormula] at b ⊢
    rw [sat.conj _ _ _ _ b hu.neg hv.neg,sat.disj _ _ _ _ a hu hv,
      ih u (by simp) m J hu (subBudget a (by simp)) (subBudget b (by simp)),
      ih v (by simp) m J hv (subBudget a (by simp)) (subBudget b (by simp)),not_or]
  · rw [neg_all hu.isUFormula] at b ⊢
    rw [sat.exs _ _ _ b hu.neg,sat.all _ _ _ a hu,not_forall]
    refine exists_congr fun j => ?_
    rw [ih u (by simp) _ _ hu (bindBudget a (by simp)) (bindBudget b (by simp))]
    tauto
  rw [neg_ex hu.isUFormula] at b ⊢
  rw [sat.all _ _ _ b hu.neg,sat.exs _ _ _ a hu,not_exists]
  refine forall_congr' fun j => ?_
  rw [ih u (by simp) _ _ hu (bindBudget a (by simp)) (bindBudget b (by simp))]
  tauto

theorem Truth.equiv (sat : Truth N E S Dom) (hu : IsSemiformula ℒₛₑₜ n u)
    (hv : IsSemiformula ℒₛₑₜ n v) (bd : equivCode u v+n ≤ N) (I : V) :
    S (equivCode u v) n I ↔ (S u n I ↔ S v n I) := by
  have l : qqOr (neg ℒₛₑₜ u) v+n ≤ N := subBudget bd (by simp [equivCode])
  have r : qqOr (neg ℒₛₑₜ v) u+n ≤ N := subBudget bd (by simp [equivCode])
  unfold equivCode at bd ⊢
  rw [sat.conj _ _ _ _ bd (by simp [hu,hv]) (by simp [hu,hv]),
    sat.disj _ _ _ _ l hu.neg hv,sat.disj _ _ _ _ r hv.neg hu,
    sat.dual hu (subBudget r (by simp)) (subBudget l (by simp)),
    sat.dual hv (subBudget l (by simp)) (subBudget r (by simp))]
  tauto

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
