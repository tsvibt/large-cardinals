module

public import Cardinals.Triples.ClauseRecipes

/-!
# A total arithmetic de Bruijn extension on zero-default address arrays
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

def ConsGraph (j I J : V) :=
  zget J 0 = j ∧ ∀ i, zget J (i+1) = zget I i

theorem consGraph_def : ℒₒᵣ-relation₃[V] ConsGraph := by
  unfold ConsGraph
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    infer_instance
  apply Definable.all
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₂.comp (F := zget)
    · infer_instance
    apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  apply DefinableFunction₂.comp (F := zget) <;> infer_instance

theorem zget_far (le : I ≤ i) : zget I i = 0 := by
  apply zget_prop_not
  right
  intro mem
  obtain ⟨_,h⟩ := mem_domain_iff.mp mem
  exact (not_lt_of_ge le) (lt_of_mem_dom h)

theorem consGraph_exists (j I : V) : ∃ J, ConsGraph j I J := by
  obtain ⟨G,head,tail⟩ := cons_exists j I I
  by_cases gm : IsMapping G
  · have ar : ℒₒᵣ-predicate[V] (fun p => p ∈ G ∧ π₁ p < I+1) := by
      apply Definable.and
      · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
      apply DefinableRel.comp (P := (· < ·))
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      infer_instance
    obtain ⟨J,mem⟩ := finite_part ar G
    have spec (i y : V) : ⟪i,y⟫ ∈ J ↔ ⟪i,y⟫ ∈ G ∧ i < I+1 := by
      rw [mem,pi₁_pair]
      exact ⟨And.right,fun h => ⟨lt_of_mem h.1,h⟩⟩
    have sub : J ⊆ G := fun _ h => ((mem _).mp h).2.1
    have jm := gm.of_subset sub
    have eq (i : V) (hi : i < I+1) : zget J i = zget G i := by
      by_cases present : i ∈ FFL.FirstOrder.Arithmetic.domain G
      · exact jm.zget_eq_of_mem ((spec _ _).mpr ⟨gm.zget_mem present,hi⟩)
      have miss : i ∉ FFL.FirstOrder.Arithmetic.domain J := by
        intro mem
        exact present (mem_domain_of_pair_mem (sub (jm.zget_mem mem)))
      rw [zget_prop_not (.inr miss),zget_prop_not (.inr present)]
    refine ⟨J,(eq 0 (zero_le.trans_lt (lt_add_one I))).trans head,?_⟩
    intro i
    rcases lt_or_ge i I with hi | hi
    · exact (eq _ (add_lt_add_left hi 1)).trans (tail i hi)
    have miss : i+1 ∉ FFL.FirstOrder.Arithmetic.domain J := by
      intro mem
      exact (not_lt_of_ge (add_le_add hi le_rfl)) ((spec _ _).mp (jm.zget_mem mem)).2
    rw [zget_prop_not (.inr miss),zget_far hi]
  refine ⟨G,head,?_⟩
  intro i
  rcases lt_or_ge i I with hi | hi
  · exact tail i hi
  rw [zget_prop_not (.inl gm),zget_far hi]

def prepend (j I : V) := Classical.epsilon (Least (ConsGraph j I))

theorem prepend_least (j I : V) : Least (ConsGraph j I) (prepend j I) := by
  have := consGraph_def (V := V)
  apply Classical.epsilon_spec
  apply least_arith _ (consGraph_exists j I)
  apply DefinableRel₃.comp (P := ConsGraph) <;> infer_instance

instance prepend_def : ℒₒᵣ-function₂[V] prepend := by
  have := consGraph_def (V := V)
  have g : ℒₒᵣ-relation₃[V] (fun J j I => Least (ConsGraph j I) J) := by
    unfold Least
    apply Definable.and
    · apply DefinableRel₃.comp (P := ConsGraph) <;> infer_instance
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    apply Definable.not
    apply DefinableRel₃.comp (P := ConsGraph) <;> infer_instance
  exact g.of_iff fun v => show v 0 = prepend (v 1) (v 2) ↔ _ from
    ⟨fun eq => eq.symm ▸ prepend_least (v 1) (v 2),fun h => h.unique (prepend_least _ _)⟩

theorem hd_addr (j I : V) : zget (prepend j I) 0 = j := (prepend_least j I).1.1
theorem tl_addr (j I i : V) : zget (prepend j I) (i+1) = zget I i := (prepend_least j I).1.2 i

def Below (s I : V) := ∀ i, zget I i < s

theorem Below.cons (old : Below s I) (hj : j < s) : Below s (prepend j I) := by
  intro i
  rcases zero_le (a := i) |>.lt_or_eq with pos | eq
  · obtain ⟨l,hl⟩ := le_iff_exists_add.mp (lt_iff_succ_le.mp pos)
    rw [zero_add,add_comm] at hl
    subst i
    rw [tl_addr]
    exact old l
  rw [← eq,hd_addr]
  exact hj

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
