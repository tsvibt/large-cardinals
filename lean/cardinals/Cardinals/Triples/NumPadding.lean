module

public import Cardinals.Triples.NumModel

/-!
# Padding the assignment of an internal set formula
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

namespace Profile.Bottom

variable {Dom : V → Prop}
variable {E : V → V → Prop} {S : V → V → V → Prop} {J : V}

theorem padding (sat : Matrix.Truth N E S Dom) (sf : IsSemiformula ℒₛₑₜ n c)
    (le : n ≤ m) (bd : c+m ≤ N) (matches' : Matches n m I J) :
    S c n I ↔ S c m J := by
  let Q := fun u : V => ∀ a b I J, IsSemiformula ℒₛₑₜ a u → a ≤ b → u+b ≤ N →
    Matches a b I J → (S u a I ↔ S u b J)
  have d : ℒₒᵣ-predicate Q := by
    have := sat.defined
    have := sf_def (M := V) ℒₛₑₜ
    unfold Q Matches
    definability
  refine Selection.strong d ?_ c n m I J sf le bd matches'
  intro q ih a b X Y hq ab bq ok
  have aq := (add_le_add le_rfl ab).trans bq
  have big := raiseForm hq ab
  rcases IsSemiformula.case_iff.mp hq with
    (⟨k,R,v,hr,hv,rfl⟩ | ⟨k,R,v,hr,hv,rfl⟩ | rfl | rfl |
     ⟨u,v,hu,hv,rfl⟩ | ⟨u,v,hu,hv,rfl⟩ | ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩)
  · have hk := (Selection.Names.rels hr).1
    rw [sat.rel _ _ _ _ _ hr hv aq,sat.rel _ _ _ _ _ hr (IsSemiformula.rel.mp big).2 bq,
      ok.term (hv.nth (show (0 : V) < k by rw [hk]; simp)),
      ok.term (hv.nth (show (1 : V) < k by rw [hk]; simp))]
  · have hk := (Selection.Names.rels hr).1
    rw [sat.nrel _ _ _ _ _ hr hv aq,sat.nrel _ _ _ _ _ hr (IsSemiformula.nrel.mp big).2 bq,
      ok.term (hv.nth (show (0 : V) < k by rw [hk]; simp)),
      ok.term (hv.nth (show (1 : V) < k by rw [hk]; simp))]
  · exact iff_of_true (sat.top _ _ aq) (sat.top _ _ bq)
  · exact iff_of_false (sat.bot _ _ aq) (sat.bot _ _ bq)
  · rw [sat.conj _ _ _ _ aq hu hv,
      sat.conj _ _ _ _ bq (raiseForm hu ab) (raiseForm hv ab)]
    exact and_congr (ih u (by simp) _ _ _ _ hu ab (subBudget bq (by simp)) ok)
      (ih v (by simp) _ _ _ _ hv ab (subBudget bq (by simp)) ok)
  · rw [sat.disj _ _ _ _ aq hu hv,
      sat.disj _ _ _ _ bq (raiseForm hu ab) (raiseForm hv ab)]
    exact or_congr (ih u (by simp) _ _ _ _ hu ab (subBudget bq (by simp)) ok)
      (ih v (by simp) _ _ _ _ hv ab (subBudget bq (by simp)) ok)
  · have le' := add_le_add ab (le_refl (1 : V))
    rw [sat.all _ _ _ aq hu,sat.all _ _ _ bq (raiseForm hu le')]
    exact forall_congr' fun j => forall_congr' fun _ => ih u (by simp) _ _ _ _ hu le' (bindBudget bq (by simp)) (ok.cons j)
  have le' := add_le_add ab (le_refl (1 : V))
  rw [sat.exs _ _ _ aq hu,sat.exs _ _ _ bq (raiseForm hu le')]
  exact exists_congr fun j => and_congr Iff.rfl (ih u (by simp) _ _ _ _ hu le' (bindBudget bq (by simp)) (ok.cons j))

theorem drop_second (x y I : V) :
    Matches 1 (1+1) (prepend y I) (prepend y (prepend x I)) := by
  constructor
  · intro i hi
    have : i = 0 := by simpa using hi
    subst i
    rw [hd_addr,hd_addr]
  intro i
  rw [← add_assoc,tl_addr,tl_addr,tl_addr]

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
