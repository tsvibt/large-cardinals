module

public import Cardinals.Triples.CapDecision

/-!
# A common positive or common negative decision on any old tuple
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
variable {A : Trial V} (s : State A D n)

def answer (b c tag : V) (side : Bool) :=
  bitAt b tag ⟪c,n+1,s.col,s.arg side⟫

def Same (b c : V) :=
  (s.answer b c 11 false ∧ s.answer b c 11 true) ∨
  (s.answer b c 12 false ∧ s.answer b c 12 true)

theorem compatible (bank : Ordered A N D b)
    (bd : c+(n+1) ≤ N) (sf : IsSemiformula ℒₛₑₜ (n+1) c)
    (cost : charge (allow b c)+1 ≤ l) (path : Chain A.t A.h l s.col W) :
    Compatible b c n s.col s.tuple s.left s.right := by
  obtain ⟨S,O,U,p,f,L,ea,ed⟩ := s.pair
  have here := s.old
  rw [ea,ed]
  rw [ea] at here
  have extended : Layout A S O U s.col W l p f :=
    ⟨L.base,L.av,L.first,L.start,L.other,L.fixed,L.sends,L.valid,L.small,L.large,path⟩
  exact compare A bank extended here bd sf cost

def reserve (k : V) := Named.twiceCost (Named.twiceCost k)

theorem agreement (bank : Ordered A N D b)
    (bd : c+(n+1) ≤ N) (sf : IsSemiformula ℒₛₑₜ (n+1) c)
    (path : Chain A.t A.h (reserve (A.h+l)) s.col W) :
    ∃ (t : State A D n), ∃ Z, Route s t ∧ Chain A.t A.h (A.h+l) t.col Z ∧ t.Same b c := by
  obtain ⟨⟨Y,pair,safe⟩,_⟩ := bank.1.2.2.2.2.2.2 _ _ bd sf
  have fit : Fit b c (n+1) := bd.trans bank.1.2.1.ge
  have room := bank.1.2.2.2.2.1
  have rh := (room.high fit.code).trans_eq bank.1.2.2.1
  have cheap := (room c fit.code).1.trans_eq bank.1.2.2.1
  have cost : charge (allow b c)+1 ≤ A.h+l := (lt_iff_succ_le.mp cheap).trans le_self_add
  have enough : charge (allow b c) ≤ A.h+l := cheap.le.trans le_self_add
  have twice : charge (allow b c) ≤ Named.twiceCost (A.h+l) :=
    enough.trans (le_add_self.trans le_add_self)
  obtain ⟨u,_,f,tail,left⟩ := s.decide false rh safe twice path
  obtain ⟨t,Z,g,last,right⟩ := u.decide true rh safe enough tail
  have ok := t.compatible bank bd sf cost last
  have col := last.source
  have pos (side : Bool) : t.answer b c 11 side ↔ Y.pos.holds t.col (t.arg side) :=
    Named.Raw.gives_bit pair.1 col rh.le (t.ready side).1
  have neg (side : Bool) : t.answer b c 12 side ↔ Y.neg.holds t.col (t.arg side) :=
    Named.Raw.gives_bit pair.2 col rh.le (t.ready side).1
  refine ⟨t,Z,.trans f g,last,?_⟩
  have small : t.answer b c 11 false ∨ t.answer b c 12 false :=
    left.imp (fun h => (pos false).mpr (g.keep false rh.le h))
      (fun h => (neg false).mpr (g.keep false rh.le h))
  have large := ((pos true).or (neg true)).mpr right
  have matchBoth := ok.agree small large
  exact small.imp (fun h => ⟨h,matchBoth.1.mp h⟩) (fun h => ⟨h,matchBoth.2.mp h⟩)

end State

end Window
end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
