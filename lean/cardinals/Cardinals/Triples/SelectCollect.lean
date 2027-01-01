module

public import Cardinals.Triples.SelectReflect

/-!
# One bound for witnesses of arbitrary internal binary formulas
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

variable {P : V → Prop} {t : V}

theorem common_budget (k : V) :
    ∃ N ≥ k+1, ∀ u ≤ k, commonCode u+(1+1) ≤ N := by
  have ar : ℒₒᵣ-relation[V] (fun u a => a = commonCode u+(1+1)) := by
    have : ℒₒᵣ-function₂[V] qqAnd := FFL.FirstOrder.Defined.to_definable ⟨qqAnd_defined.df⟩
    have : ℒₒᵣ-function₂[V] qqOr := FFL.FirstOrder.Defined.to_definable ⟨qqOr_defined.df⟩
    have : ℒₒᵣ-function₁[V] qqExs := FFL.FirstOrder.Defined.to_definable ⟨qqExsists_defined.df⟩
    have : ℒₒᵣ-function₁[V] qqAll := FFL.FirstOrder.Defined.to_definable ⟨qqForall_defined.df⟩
    unfold commonCode commonBody everyBody witnessBody
    definability
  obtain ⟨b,bound⟩ := bounded_image ar (k+1) (fun _ _ => ⟨_,rfl⟩)
  refine ⟨k+1+b,le_self_add,?_⟩
  intro u hu
  obtain ⟨_,small,rfl⟩ := bound u (le_iff_lt_succ.mp hu)
  exact small.le.trans le_add_self

theorem graph_budget (bd : commonCode u+(1+1) ≤ N) :
    u+(1+1+1+1+1) ≤ N := by
  have b : commonBody u+(1+1+1) ≤ N := bindBudget bd (by simp [commonCode])
  have c : qqAll (everyBody u)+(1+1+1) ≤ N := subBudget b (by simp [commonBody])
  have d : everyBody u+(1+1+1+1) ≤ N := bindBudget c (by simp)
  have e : qqExs (witnessBody u)+(1+1+1+1) ≤ N := subBudget d (by simp [everyBody])
  have f : witnessBody u+(1+1+1+1+1) ≤ N := bindBudget e (by simp)
  exact subBudget f (by simp [witnessBody])

/-- Inserting the three auxiliary names after the two arguments has
no effect on an ambient binary formula, including its free parameters. -/
theorem Compositional.at_witness (sat : Compositional N P)
    (sf : IsSemiformula ℒₛₑₜ (1+1) u) (bd : commonCode u+(1+1) ≤ N)
    (I X r t x y : V) :
    atWitness P u I X r t x y ↔ P ⟪u,1+1,prepend y (prepend x I)⟫ := by
  have base : Matches 0 (1+1+1) I (prepend t (prepend r (prepend X I))) := by
    refine ⟨fun i hi => (not_lt_of_ge zero_le hi).elim,?_⟩
    intro i
    rw [add_zero,← add_assoc,← add_assoc,tl_addr,tl_addr,tl_addr]
  have ok : Matches (1+1) (1+1+1+1+1) (prepend y (prepend x I))
      (prepend y (prepend x (prepend t (prepend r (prepend X I))))) := by
    simpa only [zero_add] using (base.cons x).cons y
  exact (sat.padding sf (le_self_add.trans (le_self_add.trans le_self_add)) (graph_budget bd) ok).symm

/-- The witnesses stay in the smaller region and share a bound there.
This says nothing yet about a row whose members include those witnesses. -/
def BoundedWitnesses (k : V) (P : V → Prop) (a : V) :=
  ∀ u ≤ k, IsSemiformula ℒₛₑₜ 2 u → ∀ I X, OldArgs P a I → interp P 0 X a →
    (∀ x, interp P 1 x X → ∃ y, interp P 0 y a ∧ P ⟪u,2,prepend y (prepend x I)⟫) →
    ∃ t, interp P 0 t a ∧ ∀ x, interp P 1 x X →
      ∃ y, interp P 0 y t ∧ interp P 0 y a ∧ P ⟪u,2,prepend y (prepend x I)⟫

theorem AgreesBelow.bounded (agree : AgreesBelow N P a d)
    (sat : Compositional N P) (regions : Regions P s a d)
    (budget : ∀ u ≤ k, commonCode u+(1+1) ≤ N) :
    BoundedWitnesses k P a := by
  unfold BoundedWitnesses
  rw [show (2 : V) = 1+1 by norm_num]
  intro u hu sf I X old row total
  have bd := budget u hu
  have high := raiseForm sf (show 1+1 ≤ (1+1+1+1+1 : V) from
    le_self_add.trans (le_self_add.trans le_self_add))
  have yes : ∀ x, interp P 1 x X → ∃ y, interp P 0 y a ∧ atWitness P u I X d a x y := by
    intro x hx
    obtain ⟨y,hy,hit⟩ := total x hx
    exact ⟨y,hy,(sat.at_witness sf bd I X d a x y).mpr hit⟩
  obtain ⟨t,ht,all⟩ := agree.reflect_bound sat regions high bd old row yes
  refine ⟨t,ht,?_⟩
  intro x hx
  obtain ⟨y,⟨byT,hy⟩,hit⟩ := all x hx
  exact ⟨y,byT,hy,(sat.at_witness sf bd I X a t x y).mp hit⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
