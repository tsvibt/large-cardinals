module

public import Cardinals.Triples.CapSweepCode

/-!
# Simultaneous agreement for all internal formulas at a fixed old assignment
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 3500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace Prior
open Records OnePair ArithmeticRecord SavedRecord Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax

variable {w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y : V}

namespace TrialOrder
variable (A : Trial V)

namespace Window
variable {s C J I P Q E G R L O : V}

namespace State
variable {A : Trial V} {s t : State A D n}

theorem Route.same (path : Route s t) (bank : Ordered A N D b)
    (bd : c+(n+1) ≤ N) (sf : IsSemiformula ℒₛₑₜ (n+1) c) (h : s.Same b c) :
    t.Same b c := by
  obtain ⟨⟨Y,pair,_⟩,_⟩ := bank.1.2.2.2.2.2.2 _ _ bd sf
  have fit : Fit b c (n+1) := bd.trans bank.1.2.1.ge
  have low := ((bank.1.2.2.2.2.1.high fit.code).trans_eq bank.1.2.2.1).le
  have take (side : Bool) (j : V) (Q : RankTest (par A D (n+1)) (rankAt b c))
      (eq : Gives (compile b) (addr b c (n+1) j) (frame b (n+1)) Q) :
      s.answer b c j side → t.answer b c j side := by
    intro h
    have hit := (Named.Raw.gives_bit eq s.info.2.1.edge.target low (s.ready side).1).mp h
    exact (Named.Raw.gives_bit eq t.info.2.1.edge.target low (t.ready side).1).mpr
      (path.keep side low hit)
  exact h.imp (And.imp (take false _ _ pair.1) (take true _ _ pair.1))
    (And.imp (take false _ _ pair.2) (take true _ _ pair.2))

theorem advance (s : State A D n) (bank : Ordered A N D b)
    (prev : through N b n i s.col s.tuple s.left s.right)
    (path : Chain A.t A.h (reserve (A.h+l)) s.col W) :
    ∃ (t : State A D n), ∃ Z, (s = t ∨ Route s t) ∧ Chain A.t A.h l t.col Z ∧
      through N b n (i+1) t.col t.tuple t.left t.right := by
  by_cases ok : i+(n+1) ≤ N ∧ IsSemiformula ℒₛₑₜ (n+1) i
  · obtain ⟨t,Y,go,tail,hit⟩ := s.agreement bank ok.1 ok.2 path
    obtain ⟨Z,last,_⟩ := tail.split_at (k := l) le_add_self
    refine ⟨t,Z,.inr go,last,?_⟩
    intro c hc bd sf
    rcases (lt_succ_iff_le.mp hc).lt_or_eq with ci | rfl
    · exact go.same bank bd sf (prev _ ci bd sf)
    exact hit
  have le (x : V) : x ≤ Named.twiceCost x := le_add_self.trans le_add_self
  obtain ⟨Z,last,_⟩ := path.split_at (le_add_self.trans ((le (A.h+l)).trans (le _)))
  refine ⟨s,Z,.inl rfl,last,?_⟩
  intro c hc bd sf
  rcases (lt_succ_iff_le.mp hc).lt_or_eq with ci | rfl
  · exact prev _ ci bd sf
  exact (ok ⟨bd,sf⟩).elim

/-- P can retain any arithmetic information which is preserved by
a move. The induction takes place in the original model of PA. -/
theorem sweep (s : State A D n) (bank : Ordered A N D b)
    {P₀ : V → V → V → V → Prop} (ar : ℒₒᵣ-relation₄ P₀)
    (carry : ∀ (x y : State A D n), Route x y → P₀ x.col x.tuple x.left x.right →
      P₀ y.col y.tuple y.left y.right)
    (init : P₀ s.col s.tuple s.left s.right)
    (path : Chain A.t A.h (remaining A.h k N) s.col W) :
    ∃ (t : State A D n), ∃ Z, Chain A.t A.h k t.col Z ∧ P₀ t.col t.tuple t.left t.right ∧
      ∀ c, c+(n+1) ≤ N → IsSemiformula ℒₛₑₜ (n+1) c → t.Same b c := by
  have iterateAll : ∀ i ≤ N, progress A P₀ N D b n k i := by
    refine Descent.induction ?_ ?_ ?_
    · have := progress_def A P₀ ar N D b n k
      apply Definable.imp
      · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
      apply DefinablePred.comp (P := progress A P₀ N D b n k);infer_instance
    · intro _
      exact ⟨_,_,_,_,W,s.pair,s.old,init,by simp [through],by rwa [tsub_zero]⟩
    intro i ih hi
    obtain ⟨T,u,a,d,Z,pair,old,now,prev,room⟩ := ih ((lt_add_one _).le.trans hi)
    let x : State A D n := ⟨T,u,a,d,pair,old⟩
    rw [next_budget _ _ hi] at room
    obtain ⟨y,Y,go,last,doneAt⟩ := x.advance bank prev room
    refine ⟨_,_,_,_,Y,y.pair,y.old,?_,doneAt,last⟩
    rcases go with rfl | sent
    · exact now
    exact carry x y sent now
  obtain ⟨T,u,a,d,Z,pair,old,final,whole,room⟩ := iterateAll N le_rfl
  rw [tsub_self,remaining,Selection.run_zero (extra_def _)] at room
  refine ⟨⟨T,u,a,d,pair,old⟩,Z,room,final,?_⟩
  intro c bd sf
  have small : c < N := lt_of_lt_of_le (lt_add_one c)
    ((add_le_add_right le_add_self c).trans bd)
  exact whole _ small bd sf

end State

end Window
end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
