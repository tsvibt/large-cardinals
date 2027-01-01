module

public import Cardinals.Triples.SepOpen
public import Cardinals.Triples.SepStandard
public import Cardinals.Triples.FreeAxioms

/-!
# A definable evaluation for the internal proof checker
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

variable {E : V → V → Prop} {S : V → V → V → Prop} {J : V}
variable {t : V}

open Cardinals.Triples.Reflection FFL.FirstOrder.SetTheory

theorem Room.bound (r : Room D N) (h : c < D) : c+0 ≤ N := by
  rw [add_zero]
  exact h.le.trans r.1

variable {Dom : V → Prop}

def Truth.evaluation (sat : Truth N E S Dom) (dd : ℒₒᵣ-predicate Dom) (r : Room D N) : Reflection.Evaluation D where
  ok := Allowed Dom
  sat := fun I p => S p 0 I
  okDef := allowed_def dd
  satDef := by
    have := sat.defined
    apply DefinableRel₃.comp (P := S) <;> infer_instance
  top := fun I _ h => sat.top 0 I (r.bound h)
  complement := fun I _ _ h sf a => sat.dual sf (r.bound h) (r.bound a) I
  conj := by
    intro I _ p q h sf a b
    obtain ⟨hp,hq⟩ := IsSemiformula.and.mp sf
    exact (sat.conj _ _ _ _ (r.bound h) hp hq).mpr ⟨a,b⟩
  disj := by
    intro I _ p q h sf a
    obtain ⟨hp,hq⟩ := IsSemiformula.or.mp sf
    exact (sat.disj _ _ _ _ (r.bound h) hp hq).mpr a
  drop := by
    intro I ok
    obtain ⟨J,h⟩ := remove_head I
    have mv : Move 0 J I := by simp [Move,h]
    refine ⟨J,fun i => ?_,fun p hp sf hs => (sat.move mv sf (r.bound hp) (r.bound hs)).mpr⟩
    rw [h]
    exact ok _
  fresh := by
    intro I ok p h sf b bad
    have hp := IsSemiformula.all.mp sf
    obtain ⟨x,fail⟩ := not_forall.mp (mt (sat.all _ _ I (r.bound h) hp).mpr bad)
    obtain ⟨hx,no⟩ := not_imp.mp fail
    have hb : p+(0+1) ≤ N := bindBudget (r.bound h) (by simp)
    have a := sat.fresh (p := p) (by simpa using hp) (by simpa using hb)
      (r.2 p (lt_trans (by simp) h)) (r.bound b) x I
    refine ⟨prepend x I,Allowed.push ok hx,?_,fun q hq sq hs =>
      (sat.move (Move.insert x I) sq (r.bound hq) (r.bound hs)).mp⟩
    intro yes
    exact no (by simpa using a.mp yes)
  witness := by
    intro I ok p t h sf _ ht b yes
    have hp := IsSemiformula.exs.mp sf
    have hb : p+(0+1) ≤ N := bindBudget (r.bound h) (by simp)
    have a := sat.one ht (p := p) (by simpa using hp) (by simpa using hb) (r.bound b) I
    refine (sat.exs _ _ I (r.bound h) hp).mpr ⟨addrVal 0 I t,ok _,?_⟩
    simpa using a.mp yes

def Model.evaluation (A : Model N E S) (r : Room D N) : Reflection.Evaluation D :=
  A.truth.evaluation (good_def A.arithmetic) r

theorem Model.admits_zero (A : Model N E S) : Admits E 0 := by
  intro i
  rw [zget_far zero_le]
  exact A.base

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
