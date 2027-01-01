module

public import Cardinals.Triples.ClauseCuts

/-!
# Certified histories with all previous addresses in range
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

variable (R : V → V → Prop) (ar : ℒₒᵣ-relation R) (N D s m : V)
    (P : V → V) (req : ∀ d, RequestsAt N s m d (P d))

theorem separated_open (model : V↓[ℒₒᵣ] ⊧ F) (size : Enough D N) :
    Open R N (restrict R ar N D ((initial s m P req).both (separated s m))) := by
  intro floor k
  obtain ⟨M,b,T,x,v,d,eq,high,certifiedM,seqData⟩ :=
    history_path R ar N D s m model size floor k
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
  have all : cuts s m M.w I := by
    intro i hi j hj
    rw [last i hi,joint.arrays.2 i hi]
    rcases lt_or_ge j (s+1) with lt | le
    · have small := lt_succ_iff_le.mp lt
      rw [start j lt,joint.arrays.1 j small]
      have ref : validRef s i ⟪0,j⟫ := .inl (by simp [small])
      have low := common_lower M seqData (req D) sol.full.1 hi le_rfl ref
      simpa [nameAt,output] using low
    obtain ⟨k,rfl⟩ := le_iff_exists_add.mp le
    have ki := lt_of_add_lt_add_left hj
    rw [last k (ki.trans hi),joint.arrays.2 k (ki.trans hi)]
    have ref : validRef s i ⟪1,k⟫ := .inr (by simp [ki])
    have low := common_lower M seqData (req D) sol.full.1 hi le_rfl ref
    simpa [nameAt,output] using low
  refine ⟨M,D,b,⟨pastAt M.h x m,P D,G,I⟩,B,
    ⟨eq,seqData.baseCol,seqData.bank,av,old,lo,names,certifiedM,⟨num,?_⟩,names,all⟩,high,front⟩
  intro i hi
  refine ⟨rfl,(same i hi).1.trans (last i hi).symm,?_⟩
  intro j hj
  dsimp only
  rw [(same i hi).2.2 j hj]
  unfold nameFrom
  rcases (req D i hi).2 j hj with ⟨eq0,hk⟩ | ⟨ne,hk⟩
  · rw [ite_eq_left eq0,ite_eq_left eq0,start _ (lt_succ_iff_le.mpr hk)]
  rw [ite_eq_right ne,ite_eq_right ne,last _ (hk.trans hi)]

theorem separated_truth (model : V↓[ℒₒᵣ] ⊧ F) (size : Enough D N) (room : probesFit N) :
    ∃ B : V → Prop, Realized R ar N D ((initial s m P req).both (separated s m)) B ∧
      Compositional N B := by
  let tc := orderedTest R ar D s m P req
  obtain ⟨v,act⟩ := start_active tc size (separated_open R ar N D s m P req model size)
  have pos : 0 < s+1+m := (zero_le.trans_lt (lt_add_one s)).trans_le le_self_add
  obtain ⟨f,_,p⟩ := iterate tc (schedule (instanceTask (s+1+m)))
    (schedule_def (instanceTask_def _)) size pos act
  have dp := positive_def N (s+1+m) p.defined
  have real := p.realized size
  exact ⟨_,real,dp,interp_def dp,real.atoms room,real.booleans,p.quantifiers size,
    fun _ _ _ _ _ op fit body chosen => p.witness size op fit body chosen⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
