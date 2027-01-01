module

public import Cardinals.Triples.InnerSlots
public import Cardinals.Triples.SelectBound

/-!
# Quantifying over old good names with global atomic tests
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

variable {P : V → Prop} {J : V}

def Inside (P : V → Prop) (a x : V) := interp P 0 x a ∧ Good (interp P 1) x

theorem inside_def (sat : Compositional B P) (a : V) : ℒₒᵣ-predicate (Inside P a) := by
  have := sat.relations
  have de : ℒₒᵣ-relation (interp P 1) := by
    apply DefinableRel₃.comp (P := interp P) <;> infer_instance
  have := good_def de
  unfold Inside
  apply Definable.and
  · apply DefinableRel₃.comp (P := interp P) <;> infer_instance
  apply DefinablePred.comp (P := Good (interp P 1)); infer_instance

namespace Templates

variable (K : Templates V)

def restricted : TemplateOps V where
  good n := qqAnd (underAt 0 (n-1)) (K.good n)
  eqv := K.eqv
  mem := K.mem
  dg := by
    have := K.dg
    have : ℒₒᵣ-function₂[V] qqAnd := FFL.FirstOrder.Defined.to_definable ⟨qqAnd_defined.df⟩
    have : ℒₒᵣ-function₃[V] qqRel := FFL.FirstOrder.Defined.to_definable ⟨qqRel_defined.df⟩
    have : ℒₒᵣ-function₂[V] adjoin := FFL.FirstOrder.Defined.to_definable ⟨adjoin_defined.df⟩
    have : ℒₒᵣ-function₂[V] (· - ·) := FFL.FirstOrder.Defined.to_definable ⟨sub_defined.df⟩
    unfold underAt qqBvar
    definability
  de := K.de
  dm := K.dm

theorem guard_eq (n : V) :
    K.restricted.good (n+1) = qqAnd (underAt 0 n) (K.good (n+1)) := by
  simp only [restricted,add_tsub_cancel_right]

theorem guard_ok (n : V) : IsSemiformula ℒₛₑₜ (n+1) (K.restricted.good (n+1)) := by
  rw [K.guard_eq]
  exact IsSemiformula.and.mpr ⟨under_form (zero_le.trans_lt (lt_add_one _)) (lt_add_one _),
    (K.rg _).1⟩

theorem guard_iff (sat : Compositional B P) (h : Marked a n I J)
    (bd : K.restricted.good (n+1+1)+(n+1+1) ≤ B) (x : V) :
    P ⟪K.restricted.good (n+1+1),n+1+1,prepend x J⟫ ↔ Inside P a x := by
  have g := K.rg (n+1+1)
  have i := lt_add_one (n+1)
  have j := zero_le.trans_lt i
  rw [K.guard_eq] at bd ⊢
  rw [sat.booleans.conj _ _ _ _ bd (under_form j i) g.1,
    sat.under j i (subBudget bd (by simp)),g.2 _ _ sat (subBudget bd (by simp))]
  simp only [hd_addr,tl_addr,h.2,Inside]

theorem restricted_all (sat : Compositional B P) (h : Marked a n I J)
    (sf : IsSemiformula ℒₛₑₜ (n+1+1) u)
    (bd : K.restricted.guardAll (n+1) u+(n+1) ≤ B) :
    P ⟪K.restricted.guardAll (n+1) u,n+1,J⟫ ↔
      ∀ x, Inside P a x → P ⟪u,n+1+1,prepend x J⟫ := by
  have g := K.guard_ok (n+1)
  have no : IsSemiformula ℒₛₑₜ (n+1+1) (deny (K.restricted.good (n+1+1))) :=
    equiv_form g (by simp)
  have d : qqOr (deny (K.restricted.good (n+1+1))) u+(n+1+1) ≤ B :=
    bindBudget bd (by simp [TemplateOps.guardAll])
  have b : deny (K.restricted.good (n+1+1))+(n+1+1) ≤ B := subBudget d (by simp)
  have l : qqOr (neg ℒₛₑₜ qqFalsum) (K.restricted.good (n+1+1))+(n+1+1) ≤ B :=
    subBudget b (by simp [deny,equivCode])
  have r : qqOr (neg ℒₛₑₜ (K.restricted.good (n+1+1))) qqFalsum+(n+1+1) ≤ B :=
    subBudget b (by simp [deny,equivCode])
  refine (sat.quantifiers.all _ _ _ bd (IsSemiformula.or.mpr ⟨no,sf⟩)).trans (forall_congr' fun x => ?_)
  rw [sat.booleans.disj _ _ _ _ d no sf,deny,sat.equiv g (by simp) b,
    K.guard_iff sat h (subBudget l (by simp))]
  have := sat.booleans.bot (n+1+1) (prepend x J) (subBudget r (by simp))
  tauto

theorem restricted_ex (sat : Compositional B P) (h : Marked a n I J)
    (sf : IsSemiformula ℒₛₑₜ (n+1+1) u)
    (bd : K.restricted.guardEx (n+1) u+(n+1) ≤ B) :
    P ⟪K.restricted.guardEx (n+1) u,n+1,J⟫ ↔
      ∃ x, Inside P a x ∧ P ⟪u,n+1+1,prepend x J⟫ := by
  have g := K.guard_ok (n+1)
  have d : qqAnd (K.restricted.good (n+1+1)) u+(n+1+1) ≤ B :=
    bindBudget bd (by simp [TemplateOps.guardEx])
  refine (sat.quantifiers.exs _ _ _ bd (IsSemiformula.and.mpr ⟨g,sf⟩)).trans (exists_congr fun x => ?_)
  rw [sat.booleans.conj _ _ _ _ d g sf,K.guard_iff sat h (subBudget d (by simp))]

end Templates

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
