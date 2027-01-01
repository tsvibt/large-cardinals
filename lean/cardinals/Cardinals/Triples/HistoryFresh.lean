module

public import Cardinals.Triples.HistoryCurrent

/-!
# A common observation for fresh inputs at the terminal column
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

variable {s P E nums outs : V}

structure Fresh (s m D b T x d P E nums outs W : V) : Prop where
  joint : Joint A s m D b T x d P E nums outs
  params : ∀ i < m, ∀ k < width D (depthOf P i),
    item (lastTuple A D x P E i m) k = nameFrom nums outs (refAt P i k)
  now : ∀ i < m, RecordsBits A b (formulaOf P i) (depthOf P i) (pastAt A.h x m) W
    (lastTuple A D x P E i m) (zget outs i)
  images : ∀ i < m, ∀ U, Column A.t A.h U →
    ∀ g : Action A.t (point A.t A.B A.H), g.Sends A.h (pastAt A.h x m) U →
    let X := point A.t (pastAt A.h x m) 0
    let Y := point A.t U 0
    Stable A b (formulaOf P i) (depthOf P i) U
      ((par A D (depthOf P i)).push g X Y (lastTuple A D x P E i m))
      (A.L.push g X Y (zget outs i))

theorem fresh_in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N s m floor l : V) :
    ∃ (A : Trial V) (D b T x r d W Z Y : V), A.rel = R ∧ floor ≤ A.h ∧
      Serial A N s m (cost A.h+1+l) D b T x r d ∧
      Chain A.t A.h (cost A.h+1) (pastAt A.h x m) W ∧
      Chain A.t A.h (cost A.h+1) W Z ∧ Chain A.t A.h l Z Y ∧
      ∀ P, RequestsAt N s m D P → ∃ E nums outs,
        Realization A s m D b T x r d P E ∧ Fresh A s m D b T x d P E nums outs W := by
  obtain ⟨M,D,b,T,x,r,d,eq,high,seqData⟩ :=
    serial_with model R ar N s m floor (fun h => cost h+1+l)
  obtain ⟨Y,room⟩ := room_after M seqData
  obtain ⟨W,path,tail⟩ := room.split_add
  obtain ⟨Z,spare,last⟩ := tail.split_add
  refine ⟨M,D,b,T,x,r,d,W,Z,Y,eq,high,seqData,path,spare,last,?_⟩
  intro P req
  obtain ⟨E,sol⟩ := realize M seqData req
  obtain ⟨nums,outs,common⟩ := joint_read M seqData req sol
  refine ⟨E,nums,outs,sol,common,?_,?_,?_⟩
  · exact fun _ hi _ hk => final_parameters M seqData req sol common.arrays hi hk
  · exact fun _ hi => at_last M seqData req sol.full.1 common.arrays hi W Z path spare
  exact fun _ hi _ dst g go => at_image M seqData req sol.full.1 common.arrays hi dst g go

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
