module

public import Cardinals.Triples.PowerLocation

/-!
# Append a record without enlarging the collector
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
variable {A : Trial V} {F₀ F₁ : Page V} {R : V → V → Prop} {ar : ℒₒᵣ-relation R}
    {C : Condition V m s} {args : Args V s n} {g : Word A}
theorem place_inside (run : Realizes R N C A D b F₀) (ok : allowedCode N c n)
    (args : Args V s n) (hx : x < s) (hy : y < s)
    (gap : Gap A F₀.col (zget F₀.names x) (zget F₀.names y))
    (path : Chain A.t A.h (blocks A.h (k+1)) F₀.col Y) :
    ∃ (F₁ : Page V) (W : V), Realizes R N (inside C c args hx hy) A D b F₁ ∧
      Chain A.t A.h (blocks A.h k) F₁.col W := by
  rw [insert_blocks,insertLength] at path
  obtain ⟨_,first,rest⟩ := path.split
  obtain ⟨_,second,rest⟩ := rest.split
  obtain ⟨_,third,rest⟩ := rest.split
  obtain ⟨_,fourth,rest⟩ := rest.split
  obtain ⟨U,front,rest⟩ := rest.split_add
  obtain ⟨q,ready,read⟩ := args.prepare D run.names
  have one := (first.trans second).trans third
  have edge := (one.trans fourth).trans front.edge
  obtain ⟨z,fresh,small,lower,upper⟩ := gap.locate run.bank run.baseCol run.av
    (run.names _ hx) (run.names _ hy) one fourth front ok ready
  obtain ⟨F,saved,moved⟩ := ledger_step A run.ledger run.av edge
  obtain ⟨P',G,kept,copy,code,dep,param,out⟩ := append_kept A saved fresh
  have move : Carries A D F₀.codes m F₀.col F₀.entries U G (.unit _ _) := by
    intro i hi
    unfold tupleOf labelOf
    rw [(copy i hi).2]
    exact moved i hi
  have past := earlier_move A run.ledger run.below move
    (by rw [Action.unit_apply]; exact A.t.table.le_of_lt (edge.sep zero_le zero_le)) edge.target
  have below : TopsBelow A (m+1) U G := by
    intro i hi
    rcases (lt_succ_iff_le.mp hi).lt_or_eq with lt | rfl
    · exact past i lt
    rwa [out]
  have go : Move A F₀.col U (.unit _ _) := ⟨run.av,run.av.next edge,.inl ⟨edge,rfl⟩⟩
  obtain ⟨J,good,same⟩ := go.names run.names
  have valid := (kept m (lt_add_one m)).2.1
  obtain ⟨L,all,mov,last⟩ := same.append good valid
  have shift : Shift A D m s F₀ ⟨U,P',G,L⟩ (.unit _ _) :=
    ⟨go,fun _ hi => (copy _ hi).1,move,mov⟩
  have params : args.uses D L (tupleOf G m) := by
    rw [param]; exact Args.send read mov
  obtain ⟨W,room,_⟩ := rest.split_at (show blocks A.h k ≤ _ from le_add_self.trans le_add_self)
  refine ⟨⟨U,P',G,L⟩,W,⟨run.rel,run.baseCol,run.bank,go.dst,kept,below,all,C.carry shift run.seen,
    code,dep,params,last.symm,valid,fun i hi => all i (hi.trans (lt_add_one s)),?_,?_⟩,room⟩
  · change under A.w (zget L x) (labelOf G m)
    rw [out,mov x hx]
    exact lower
  change under A.w (labelOf G m) (zget L y)
  rw [out,mov y hy]
  exact upper

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
