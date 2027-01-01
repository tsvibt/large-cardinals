module

public import Cardinals.Triples.ClauseDual

/-!
# Preserving internal truth under extra unused bound variables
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

variable {P : V → Prop} {J : V}

def Matches (n m I J : V) :=
  (∀ i < n, zget I i = zget J i) ∧ ∀ i, zget I (i+n) = zget J (i+m)

theorem Matches.cons (ok : Matches n m I J) (j : V) :
    Matches (n+1) (m+1) (prepend j I) (prepend j J) := by
  constructor
  · intro i hi
    rcases zero_le (a := i) |>.lt_or_eq with pos | eq
    · obtain ⟨l,hl⟩ := le_iff_exists_add.mp (lt_iff_succ_le.mp pos)
      rw [zero_add,add_comm] at hl
      subst i
      rw [tl_addr,tl_addr]
      exact ok.1 l (lt_of_add_lt_add_right hi)
    rw [← eq,hd_addr,hd_addr]
  intro i
  rw [← add_assoc,← add_assoc,tl_addr,tl_addr,ok.2]

theorem Matches.term (ok : Matches n m I J) (sf : IsSemiterm ℒₛₑₜ n u) :
    addrVal n I u = addrVal m J u := by
  rcases Selection.Names.vars sf with ⟨j,lt,rfl⟩ | ⟨j,rfl⟩
  · rw [addrVal,addrVal,bound_position,bound_position,ok.1 _ lt]
  rw [addrVal,addrVal,free_position,free_position,ok.2]

theorem raiseForm (sf : IsSemiformula ℒₛₑₜ n u) (le : n ≤ m) :
    IsSemiformula ℒₛₑₜ m u := ⟨sf.1,sf.2.trans le⟩

theorem Compositional.padding (sat : Compositional N P) (sf : IsSemiformula ℒₛₑₜ n c)
    (le : n ≤ m) (bd : c+m ≤ N) (matches' : Matches n m I J) :
    P ⟪c,n,I⟫ ↔ P ⟪c,m,J⟫ := by
  let Q := fun u : V => ∀ a b I J, IsSemiformula ℒₛₑₜ a u → a ≤ b → u+b ≤ N →
    Matches a b I J → (P ⟪u,a,I⟫ ↔ P ⟪u,b,J⟫)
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
    rw [sat.atoms.rel _ _ _ _ _ hr hv aq,sat.atoms.rel _ _ _ _ _ hr (IsSemiformula.rel.mp big).2 bq,
      ok.term (hv.nth (show (0 : V) < k by rw [hk]; simp)),
      ok.term (hv.nth (show (1 : V) < k by rw [hk]; simp))]
  · have hk := (Selection.Names.rels hr).1
    rw [sat.atoms.nrel _ _ _ _ _ hr hv aq,sat.atoms.nrel _ _ _ _ _ hr (IsSemiformula.nrel.mp big).2 bq,
      ok.term (hv.nth (show (0 : V) < k by rw [hk]; simp)),
      ok.term (hv.nth (show (1 : V) < k by rw [hk]; simp))]
  · exact iff_of_true (sat.booleans.top _ _ aq) (sat.booleans.top _ _ bq)
  · exact iff_of_false (sat.booleans.bot _ _ aq) (sat.booleans.bot _ _ bq)
  · rw [sat.booleans.conj _ _ _ _ aq hu hv,
      sat.booleans.conj _ _ _ _ bq (raiseForm hu ab) (raiseForm hv ab)]
    exact and_congr (ih u (by simp) _ _ _ _ hu ab (subBudget bq (by simp)) ok)
      (ih v (by simp) _ _ _ _ hv ab (subBudget bq (by simp)) ok)
  · rw [sat.booleans.disj _ _ _ _ aq hu hv,
      sat.booleans.disj _ _ _ _ bq (raiseForm hu ab) (raiseForm hv ab)]
    exact or_congr (ih u (by simp) _ _ _ _ hu ab (subBudget bq (by simp)) ok)
      (ih v (by simp) _ _ _ _ hv ab (subBudget bq (by simp)) ok)
  · have le' := add_le_add ab (le_refl (1 : V))
    rw [sat.quantifiers.all _ _ _ aq hu,sat.quantifiers.all _ _ _ bq (raiseForm hu le')]
    exact forall_congr' fun j => ih u (by simp) _ _ _ _ hu le' (bindBudget bq (by simp)) (ok.cons j)
  have le' := add_le_add ab (le_refl (1 : V))
  rw [sat.quantifiers.exs _ _ _ aq hu,sat.quantifiers.exs _ _ _ bq (raiseForm hu le')]
  exact exists_congr fun j => ih u (by simp) _ _ _ _ hu le' (bindBudget bq (by simp)) (ok.cons j)

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
