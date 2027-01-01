module

public import Cardinals.Triples.RawHistory

/-!
# One definable choice of signs on all names of an internal history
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

/-- Start the old serial construction at a certified full-height trial.
The ledger and numeral tuples can evolve without changing its bank. -/
theorem history_path (model : V↓[ℒₒᵣ] ⊧ F) (size : Enough D N) (floor k : V) :
    ∃ (A : Trial V) (b T x r d : V), A.rel = R ∧ floor ≤ A.h ∧
      certified R ar N D A D b ∧ Serial A N s m (blocks A.h k) D b T x r d := by
  obtain ⟨M,b,F₀,Y,run,high,path⟩ :=
    initial_path R ar N D s model size floor (fun h => span h m (blocks h k)+1)
  obtain ⟨U,edge,x,seqData,head,_⟩ := path.split
  have into : Edge M.t M.h F₀.col (zget x 0) := by rw [head]; exact edge
  have each := fun i hi => interval M run.bank run.baseCol run.av into seqData (i := i) hi
  obtain ⟨r,hr⟩ := several M each
  exact ⟨M,b,F₀.col,x,r,F₀.names,run.rel,high,run.seen.1,run.baseCol,run.bank,run.av,into,seqData,
    run.seen.2,fun i hi => (each i hi).1,fun i hi => (hr i hi).1,fun i hi => (hr i hi).2⟩

variable (P : V → V) (req : ∀ d, RequestsAt N s m d (P d))

theorem history_open (model : V↓[ℒₒᵣ] ⊧ F) (size : Enough D N) :
    Open R N (restrict R ar N D (initial s m P req)) := by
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
  refine ⟨M,D,b,⟨pastAt M.h x m,P D,G,I⟩,B,
    ⟨eq,seqData.baseCol,seqData.bank,av,old,lo,names,certifiedM,num,?_⟩,high,front⟩
  intro i hi
  refine ⟨rfl,(same i hi).1.trans (last i hi).symm,?_⟩
  intro j hj
  dsimp only
  rw [(same i hi).2.2 j hj]
  unfold nameFrom
  rcases (req D i hi).2 j hj with ⟨eq0,hk⟩ | ⟨ne,hk⟩
  · rw [ite_eq_left eq0,ite_eq_left eq0,start _ (lt_succ_iff_le.mpr hk)]
  rw [ite_eq_right ne,ite_eq_right ne,last _ (hk.trans hi)]

/-- One definable selection for every legal sign request on the joint
names of an arbitrary internal history. Both polarities agree exactly
at every bounded common realization supplied by this theorem. -/
theorem history_in_model (model : V↓[ℒₒᵣ] ⊧ F) (size : Enough D N) :
    ∃ P₀ : V → Prop, (ℒₒᵣ-predicate P₀) ∧
      ∀ u h k : V, ∃ (A : Trial V) (b : V) (F₀ : Page V) (Y : V),
        Realizes R N (restrict R ar N D (initial s m P req)) A D b F₀ ∧ h ≤ A.h ∧
        Chain A.t A.h (blocks A.h (k+1)) F₀.col Y ∧
        Agrees P₀ N (s+1+m) u (Tokens.frame D b F₀.col F₀.names) := by
  obtain ⟨P₀,defP,agree⟩ := agreement (history_room R ar D s m P req size)
    (history_open R ar N D s m P req model size)
  refine ⟨P₀,defP,?_⟩
  intro u h k
  obtain ⟨M,d,b,F₀,Y,run,high,path,all⟩ := agree u h k
  have eq : d = D := run.seen.1.1
  subst d
  exact ⟨M,b,F₀,Y,run,high,path,all⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
