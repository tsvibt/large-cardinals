module

public import Cardinals.Triples.ClausePadding

/-!
# Equality of truth values expressed inside the bounded language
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

def equivCode (u v : V) :=
  qqAnd (qqOr (neg ℒₛₑₜ u) v) (qqOr (neg ℒₛₑₜ v) u)

theorem equiv_form (hu : IsSemiformula ℒₛₑₜ n u) (hv : IsSemiformula ℒₛₑₜ n v) :
    IsSemiformula ℒₛₑₜ n (equivCode u v) := by simp [equivCode,hu,hv]

theorem Compositional.equiv (sat : Compositional N P) (hu : IsSemiformula ℒₛₑₜ n u)
    (hv : IsSemiformula ℒₛₑₜ n v) (bd : equivCode u v+n ≤ N) (I : V) :
    P ⟪equivCode u v,n,I⟫ ↔ (P ⟪u,n,I⟫ ↔ P ⟪v,n,I⟫) := by
  have l : qqOr (neg ℒₛₑₜ u) v+n ≤ N := subBudget bd (by simp [equivCode])
  have r : qqOr (neg ℒₛₑₜ v) u+n ≤ N := subBudget bd (by simp [equivCode])
  unfold equivCode at bd ⊢
  rw [sat.booleans.conj _ _ _ _ bd (by simp [hu,hv]) (by simp [hu,hv]),
    sat.booleans.disj _ _ _ _ l hu.neg hv,sat.booleans.disj _ _ _ _ r hv.neg hu,
    sat.dual hu (subBudget r (by simp)) (subBudget l (by simp)),
    sat.dual hv (subBudget l (by simp)) (subBudget r (by simp))]
  tauto

def filterCode (u : V) := qqAnd guard02 u
def checkCode (u : V) := equivCode (probe 1) (filterCode u)
def existsCode (u : V) := qqExs (qqAll (checkCode u))

theorem filter_form (hu : IsSemiformula ℒₛₑₜ (1 : V) u) :
    IsSemiformula ℒₛₑₜ (1+1+1) (filterCode u) := by
  have high : IsSemiformula ℒₛₑₜ (1+1+1) u := raiseForm hu (le_self_add.trans le_self_add)
  simp only [filterCode,IsSemiformula.and]
  exact ⟨guard_form _root_.zero_lt_one,high⟩

theorem check_form (hu : IsSemiformula ℒₛₑₜ (1 : V) u) :
    IsSemiformula ℒₛₑₜ (1+1+1) (checkCode u) := by
  apply equiv_form _ (filter_form hu)
  simp [probe,binary_rel (V := V) (r := 1) (.inr rfl)]

theorem exists_form (hu : IsSemiformula ℒₛₑₜ (1 : V) u) :
    IsSemiformula ℒₛₑₜ 1 (existsCode u) := by simpa [existsCode] using check_form hu

theorem check_bound (bd : existsCode u+1 ≤ N) : checkCode u+(1+1+1) ≤ N :=
  bindBudget (bindBudget bd (show qqAll (checkCode u) < existsCode u by simp [existsCode])) (by simp)

theorem filter_bound (bd : checkCode u+(1+1+1) ≤ N) : filterCode u+(1+1+1) ≤ N := by
  have h : qqOr (neg ℒₛₑₜ (probe 1)) (filterCode u) + (1+1+1) ≤ N :=
    subBudget bd (by simp [checkCode,equivCode])
  exact subBudget h (by simp)

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
