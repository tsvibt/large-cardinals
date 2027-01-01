module

public import Cardinals.Triples.RetainOutcome

/-!
# Choose one decision before the height and residual length are specified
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

theorem at_bounds (R : V → V → Prop) (N s m c n : V) (P refs : V → V) (hr : 5+1 ≤ r)
    (C : ∀ (A : Trial V) (D _b : V), RankTest ((par A D n).prod A.L) r)
    (model : V↓[ℒₒᵣ] ⊧ F) (ar : ℒₒᵣ-relation R)
    (req : ∀ D, RequestsAt N s m D (P D)) (ok : allowedCode N c n)
    (args : ∀ D, ∀ i < width D n, validRef s m (zget (refs D) i)) (floor l : V) :
    ∃ yes, Outcome R N s m c n P refs hr C yes floor l := by
  obtain ⟨M,D,b,T,x,v,d,eq,high,seqData⟩ :=
    serial_with model R ar N s m (floor+(r+1))
      (fun h => insertLength h l+1+insertLength h l)
  have small : r < M.h := (lt_add_one r).trans_le (le_add_self.trans high)
  have av := seqData.initial.next (input_edge M seqData le_rfl)
  obtain ⟨Y,room⟩ := room_after M seqData
  rw [add_comm (cost M.h+1)] at room
  obtain ⟨B,front,_⟩ := room.split_add
  obtain ⟨E,sol⟩ := realize M seqData (req D)
  obtain ⟨nums,outs,joint⟩ := joint_read M seqData (req D) sol
  obtain ⟨G,old,same⟩ := collect_records M seqData (req D) sol joint.arrays
  have lo := earlier_final M seqData (req D) sol.full.1 joint.arrays
    (G := G) (fun i hi => (same i hi).1)
  obtain ⟨q,input,read⟩ := next_tuple M joint (refs D) (args D)
  obtain ⟨g,X,J,U,P',G',W,Z,Y',_,_,moved,extra,_,choice,path,tail,spare⟩ :=
    decide_and_extend M seqData.bank seqData.baseCol av old lo front ok input
      ((qual M D n).raise M.high) input.2 (guardedWitness M D n hr (C M D b)) small
  have ans : ∃ yes, ResultAt M D n hr (C M D b) U (tupleOf G' m) yes := by
    rcases choice with no | ⟨z,valid,hit,full⟩
    · exact ⟨false,no⟩
    have good : M.E.holds U (π₂ ⟪tupleOf G' m,z⟫) := full
    rw [pi₂_pair] at good
    exact ⟨true,z,⟨valid,good⟩,hit⟩
  obtain ⟨yes,result⟩ := ans
  exact ⟨yes,M,D,b,T,x,d,v,E,nums,outs,pastAt M.h x m,G,q,g,X,J,U,P',G',W,Z,Y',
    eq,le_self_add.trans high,small,av.height,seqData.bank,rfl,sol,joint,old,
    fun i hi => (same i hi).1,read,moved,extra,result,path,tail,spare⟩

/-- One side is realizable for arbitrarily large demands simultaneously.
The request list and the reference array can depend on the tuple width
parameter D. The selected side is independent of all trial parameters. -/
theorem open_decision (R : V → V → Prop) (N s m c n : V) (P refs : V → V) (hr : 5+1 ≤ r)
    (C : ∀ (A : Trial V) (D _b : V), RankTest ((par A D n).prod A.L) r)
    (model : V↓[ℒₒᵣ] ⊧ F) (ar : ℒₒᵣ-relation R)
    (req : ∀ D, RequestsAt N s m D (P D)) (ok : allowedCode N c n)
    (args : ∀ D, ∀ i < width D n, validRef s m (zget (refs D) i)) :
    ∃ yes, ∀ h l, ∃ H L, h ≤ H ∧ l ≤ L ∧ Outcome R N s m c n P refs hr C yes H L := by
  by_cases all : ∀ h l, ∃ H L, h ≤ H ∧ l ≤ L ∧ Outcome R N s m c n P refs hr C true H L
  · exact ⟨true,all⟩
  obtain ⟨x,hx⟩ := not_forall.mp all
  obtain ⟨y,miss⟩ := not_forall.mp hx
  refine ⟨false,?_⟩
  intro h l
  obtain ⟨yes,hit⟩ := at_bounds R N s m c n P refs hr C model ar req ok args (h+x) (l+y)
  cases yes with
  | false => exact ⟨_,_,le_self_add,le_self_add,hit⟩
  | true => exact (miss ⟨_,_,le_add_self,le_add_self,hit⟩).elim

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
