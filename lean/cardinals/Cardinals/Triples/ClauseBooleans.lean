module

public import Cardinals.Triples.ClausePair
public import Cardinals.Triples.ClauseQuantifiers

/-!
# Classical Boolean operations on the global selection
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

variable {R : V → V → Prop} {ar : ℒₒᵣ-relation R} {C : Condition V m a}
    {tc : Test R ar N D C} {tasks : V → V → V} {f : V → V}
variable {P : V → Prop}

theorem Realized.binary (real : Realized R ar N D C P) (op : BinaryOp z c u v)
    (fit : fitsAt N c n) (hu : IsSemiformula ℒₛₑₜ n u) (hv : IsSemiformula ℒₛₑₜ n v) (I : V) :
    Chosen P z c n I ↔ Chosen P z u n I ∧ Chosen P z v n I := by
  have lo : Below (a+(I+1)) I := fun i =>
    ((get_le I i).trans_lt (lt_add_one I)).trans_le le_add_self
  obtain ⟨M,b,F₀,W,run,_,path,eq⟩ := real (I+1) 0 0
  obtain ⟨q,ok,read⟩ := Aligned.make D n lo run.names
  obtain ⟨fitB,high,_⟩ := limits run fit
  obtain ⟨uc,vc⟩ := op.lt
  obtain ⟨Y,Z,ru,rv,left,right,ys,zs,out⟩ := (recipes run).binary fitB
    (op.block fitB) (slot_tags z) uc vc hu hv
  have rh := (lt_add_one (allow b c)).trans ((lt_add_one _).trans high)
  have col := run.av.edge.target
  have e₁ := exact_pair_at (fit.child uc hu) lo read ok col (ru.trans rh.le) left eq
  have e₂ := exact_pair_at (fit.child vc hv) lo read ok col (rv.trans rh.le) right eq
  have e := exact_pair_at fit lo read ok col high.le out eq
  have room := run.bank.1.2.2.2.2.1
  have sa := (ys.weaken (room.cost fitB.code uc)).pad run.baseCol ru rh
  have sb := (zs.weaken (room.cost fitB.code vc)).pad run.baseCol rv rh
  have budget : 0+1+allow b c+1 ≤ blocks M.h (0+1) := by
    apply le_trans _ (height_blocks M.h 0)
    rw [zero_add,add_comm (1 : V) (allow b c)]
    exact high.le
  obtain ⟨U,first,_⟩ := path.split_at budget
  exact e.1.trans ((pair_iff run.baseCol high sa sb run.av first ok.1 ok.2
    e₁.2 e₂.2 e.2).trans (and_congr e₁.1.symm e₂.1.symm))

structure Booleans (N : V) (P : V → Prop) : Prop where
  top : ∀ n I, qqVerum+n ≤ N → P ⟪qqVerum,n,I⟫
  bot : ∀ n I, qqFalsum+n ≤ N → ¬P ⟪qqFalsum,n,I⟫
  conj : ∀ u v n I, qqAnd u v+n ≤ N → IsSemiformula ℒₛₑₜ n u → IsSemiformula ℒₛₑₜ n v →
    (P ⟪qqAnd u v,n,I⟫ ↔ P ⟪u,n,I⟫ ∧ P ⟪v,n,I⟫)
  disj : ∀ u v n I, qqOr u v+n ≤ N → IsSemiformula ℒₛₑₜ n u → IsSemiformula ℒₛₑₜ n v →
    (P ⟪qqOr u v,n,I⟫ ↔ P ⟪u,n,I⟫ ∨ P ⟪v,n,I⟫)

theorem Realized.booleans (real : Realized R ar N D C P) : Booleans N P := by
  have low (I : V) : Below (a+(I+1)) I := fun i =>
    ((get_le I i).trans_lt (lt_add_one I)).trans_le le_add_self
  constructor
  · intro n I bound
    obtain ⟨M,b,F₀,W,run,_,_,eq⟩ := real (I+1) 0 0
    obtain ⟨q,ok,read⟩ := Aligned.make D n (low I) run.names
    have fit : fitsAt N qqVerum n := ⟨bound,by simp⟩
    obtain ⟨fitB,high,_⟩ := limits run fit
    have hit := (recipes run).verum fitB (run.av.edge.target.truncate high.le) ok.1
    exact ((eq _ (fit.legal (low I))).1.mpr ((on_tuple fit (low I) read b F₀.col 0).mpr
      (by simpa [slot] using hit)))
  · intro n I bound
    obtain ⟨M,b,F₀,W,run,_,_,eq⟩ := real (I+1) 0 0
    obtain ⟨q,ok,read⟩ := Aligned.make D n (low I) run.names
    have fit : fitsAt N qqFalsum n := ⟨bound,by simp⟩
    obtain ⟨fitB,high,_⟩ := limits run fit
    have hit := (recipes run).falsum fitB (run.av.edge.target.truncate high.le) ok.1
    exact ((eq _ (fit.legal (low I))).2.mpr ((on_tuple fit (low I) read b F₀.col 1).mpr
      (by simpa [slot] using hit)))
  · intro u v n I bound hu hv
    have op : BinaryOp 0 (qqAnd u v) u v := .inl ⟨rfl,rfl⟩
    simpa [Chosen] using real.binary op ⟨bound,by simp [hu,hv]⟩ hu hv I
  intro u v n I bound hu hv
  have op : BinaryOp 1 (qqOr u v) u v := .inr ⟨by simp,rfl⟩
  have neg := real.binary op ⟨bound,by simp [hu,hv]⟩ hu hv I
  simp only [Chosen,_root_.one_ne_zero,iff_false] at neg
  exact Classical.byContradiction fun h => by
    apply h
    constructor
    · intro yes
      exact Classical.byContradiction fun no =>
        neg.mpr ⟨fun l => no (.inl l),fun r => no (.inr r)⟩ yes
    intro some
    exact Classical.byContradiction fun no => some.elim (neg.mp no).1 (neg.mp no).2

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
