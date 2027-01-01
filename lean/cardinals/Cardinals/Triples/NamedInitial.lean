module

public import Cardinals.Triples.NamedArgs

/-!
# Starting from any legal internal history in PA plus F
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
namespace Named

variable {s P E G J I L M : V} {A : Trial V}

theorem initial_open (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N s m : V) (P : V → V) (req : ∀ D, RequestsAt N s m D (P D)) :
    Open R N (initial s m P req) := by
  intro floor k
  obtain ⟨M,D,b,T,x,v,d,eq,high,seqData⟩ :=
    serial_with model R ar N s m floor (fun h => blocks h k)
  have av := seqData.initial.next (input_edge M seqData le_rfl)
  obtain ⟨Y,room⟩ := room_after M seqData
  rw [add_comm (cost M.h+1)] at room
  obtain ⟨B,front,_⟩ := room.split_add
  obtain ⟨E,sol⟩ := realize M seqData (req D)
  obtain ⟨nums,outs,joint⟩ := joint_read M seqData (req D) sol
  obtain ⟨G,old,same⟩ := collect_records M seqData (req D) sol joint.arrays
  have lo := earlier_final M seqData (req D) sol.full.1 joint.arrays
    (G := G) (fun i hi => (same i hi).1)
  obtain ⟨I,start,last⟩ := append_letters nums (s+1) outs m
  have num (i) (hi : i ≤ s) : M.Number (pastAt M.h x m) i (zget I i) := by
    rw [start i (lt_succ_iff_le.mpr hi)]
    exact joint.numbers i hi
  have names : Names M (s+1+m) (pastAt M.h x m) I := by
    intro i hi
    rcases lt_or_ge i (s+1) with lt | le
    · have hn := num i (lt_succ_iff_le.mp lt)
      exact ⟨hn.1,hn.2.1⟩
    obtain ⟨j,rfl⟩ := le_iff_exists_add.mp le
    have hj := lt_of_add_lt_add_left hi
    rw [last j hj]
    exact joint.labels j hj
  refine ⟨M,D,b,⟨pastAt M.h x m,P D,G,I⟩,B,
    ⟨eq,seqData.baseCol,seqData.bank,av,old,lo,names,num,?_⟩,high,front⟩
  intro i hi
  refine ⟨rfl,(same i hi).1.trans (last i hi).symm,?_⟩
  intro j hj
  dsimp only
  rw [(same i hi).2.2 j hj]
  unfold nameFrom
  rcases (req D i hi).2 j hj with ⟨eq0,hk⟩ | ⟨ne,hk⟩
  · rw [ite_eq_left eq0,ite_eq_left eq0,start _ (lt_succ_iff_le.mpr hk)]
  rw [ite_eq_right ne,ite_eq_right ne,last _ (hk.trans hi)]

end Named
end TrialOrder
end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
