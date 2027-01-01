module

public import Cardinals.Triples.RetainRead

/-!
# One more request after an arbitrary internal history in every model of F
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

/-- First choose the trial and the arrays, then receive the initial
history. The next formula and its parameters may depend on the realized
history. The unused suffix has length l in the original arithmetic model. -/
theorem extend_in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N s m floor l : V) :
    ∃ (A : Trial V) (D b T x r d : V), A.rel = R ∧ floor ≤ A.h ∧
      Serial A N s m (insertLength A.h l) D b T x r d ∧
      (let S := pastAt A.h x m
       Available A.t A.H A.h A.B S ∧
       ∀ P, RequestsAt N s m D P → ∃ E nums outs G,
         Realization A s m D b T x r d P E ∧ Joint A s m D b T x d P E nums outs ∧
         Ledger A D b P m S G ∧ TopsBelow A m S G ∧
         (∀ i < m, labelOf G i = zget outs i ∧ tupleOf G i = lastTuple A D x P E i m ∧
           ∀ j < width D (depthOf P i), item (tupleOf G i) j = nameFrom nums outs (refAt P i j)) ∧
         ∀ c n, allowedCode N c n → ∀ q, readyAt A D S n q →
           ∃ U P' G' W Z Y, Added A D b P m S G c n q U P' G' ∧
             Chain A.t A.h (cost A.h+1) U W ∧ Chain A.t A.h (cost A.h+1) W Z ∧
             Chain A.t A.h l Z Y) := by
  obtain ⟨M,D,b,T,x,r,d,eq,high,seqData⟩ :=
    serial_with model R ar N s m floor (fun h => insertLength h l)
  have av := seqData.initial.next (input_edge M seqData le_rfl)
  obtain ⟨Y,room⟩ := room_after M seqData
  rw [add_comm (cost M.h+1)] at room
  obtain ⟨B,front,_⟩ := room.split_add
  refine ⟨M,D,b,T,x,r,d,eq,high,seqData,av,?_⟩
  intro P req
  obtain ⟨E,sol⟩ := realize M seqData req
  obtain ⟨nums,outs,joint⟩ := joint_read M seqData req sol
  obtain ⟨G,old,same⟩ := collect_records M seqData req sol joint.arrays
  have lo := earlier_final M seqData req sol.full.1 joint.arrays
    (G := G) (fun i hi => (same i hi).1)
  refine ⟨E,nums,outs,G,sol,joint,old,lo,same,?_⟩
  intro c n ok q input
  obtain ⟨U,P',G',W,Z,extra,path,tail,spare⟩ :=
    extend_ledger M seqData.bank seqData.baseCol av old lo front ok input
  exact ⟨U,P',G',W,Z,B,extra,path,tail,spare⟩

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
