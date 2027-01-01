module

public import Cardinals.Triples.SelectBoundary

/-!
# Installing a true record below the larger cutoff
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

/-- The new record is located at S₅. Its boundary is chosen separately
to cover the region defined by v, including at later readings. -/
theorem install_between (bank : TrialOrder.Ordered A N D b) (bd : qqVerum+(0+1+1) ≤ N)
    (pair : Paired A T a d) (gap : Gap A.w a)
    (hv : A.L.valid (point A.t T 0) v) (old : mixed A ⟪v,a⟫)
    (front : Chain A.t A.h (frontSize A.h) T X)
    (path : Chain A.t A.h (cost A.h+1) X Y) (tail : Chain A.t A.h (cost A.h+1) Y Z) :
    ∃ q r, Kept A D b qqVerum 0 X q r ∧ Encloses A.w (passLabel A T X v) r ∧
      inside A.w r (passLabel A T X d) := by
  obtain ⟨S,O,U,p,f,L,rfl,rfl⟩ := pair
  obtain ⟨cut,large,low,le⟩ := choose_boundary A L.small gap hv old
  obtain ⟨stage,loc⟩ := install_at A bank L.base cut large low L.av L.first L.start front path tail
  have seen : Present A.t A.H A.B (coord A.t S 0) 0 :=
    (present_iff A.t A.H A.B 0 (point A.t S 0)).mpr
      ⟨A.B,.nil (L.base.truncate tsub_le_self),A.t.table.lt_of_le_of_lt
        (L.base.mono tsub_le_self le_rfl) L.av.start⟩
  obtain ⟨z,num⟩ := A.number seen le_rfl
  obtain ⟨I,all⟩ := constant_array z (width D 0)
  obtain ⟨q,last,each⟩ := from_array I (width D 0) 0
  have itemZ (i) (hi : i < width D 0) : item q i = z := by
    rw [each i hi,add_zero,all i hi]
  have input : readyAt A D S 0 q :=
    ⟨⟨last,fun i hi => by rw [itemZ i hi];exact num.1⟩,
      fun i hi => by rw [itemZ i hi];exact num.2.1⟩
  obtain ⟨r,held,eq,top,src⟩ := loc qqVerum 0 bd (by simp) q input.1 input.2
  have edge := stage.2.2.2.2.1
  have good := (par A D 0).extend_valid input.1 (A.t.table.le_of_lt (edge.sep zero_le zero_le))
    path.source.start
  have full := (qual A D 0).pass edge A.high L.av.start input.1 input.2
  have recT := held Y Z path tail
  have hr := recT.1
  refine ⟨_,r,⟨⟨good,full⟩,⟨hr,recT.2.1⟩,durable A stage.2.2.1 good src⟩,?_,?_⟩
  · have step := front.edge
    have next := A.L.extend_valid hv (A.t.table.le_of_lt (step.sep zero_le zero_le)) step.target.start
    let j : Labels (carrier A.w) := ⟨boundary r,((raw A).ordered.coherent A.t hr).1⟩
    have back := (A.t.rep.le (topOf A next) (topOf A hv)).mp (top_pass A hv step).1
    exact (A.t.rep.le (topOf A next) j).mpr
      (A.t.table.le_trans back (A.t.table.le_trans le ((A.t.rep.le cut j).mp eq.1)))
  have av := L.av.next (L.first.trans L.start)
  let g : Word A := .unit _ _
  have go : Named.Move A T X g := ⟨av,av.next front.edge,.inl ⟨front.edge,rfl⟩⟩
  have same : g.Sends A.h O O := by
    intro i _
    rw [show g.fn _ = _ from Action.unit_apply _ _ _]
    exact A.t.table.tie_refl _
  have after := next_mark A L.large go same
  have high := (lt_add_one (5 : V)).le.trans A.high
  have cap := (A.t.rep.le (topOf A hr) (point A.t S 5)).mp top.2
  exact (inside_iff A hr after.1.1).mpr ⟨after.2.1,A.t.table.lt_of_lt_of_le
    (A.t.table.lt_of_le_of_lt cap (L.first.sep high zero_le)) (after.2.2 0 zero_le).1⟩

end Window
end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
