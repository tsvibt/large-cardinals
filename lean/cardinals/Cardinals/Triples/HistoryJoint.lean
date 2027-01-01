module

public import Cardinals.Triples.HistoryFinal

/-!
# All requests read on the very same arrays of labels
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

variable {s C J I P Q E G R L Y' : V}

/-- A single column with one representative per number and per output. -/
structure Joint (s m D b T x d P E nums outs : V) : Prop where
  arrays : FinalNames A s m T x d E nums outs
  numbers : ∀ k ≤ s, A.Number (pastAt A.h x m) k (zget nums k)
  labels : ∀ i < m, usable A (pastAt A.h x m) (zget outs i)
  ordered : ∀ i k, i < k → k < m → ¬leq A.w (π₁ (zget outs k)) (π₁ (zget outs i))
  read : ∀ i < m, ∀ u v, validRef s i u → validRef s i v →
    let S := putAt A.h x i
    let W := pastAt A.h x m
    let c := formulaOf P i
    let n := depthOf P i
    let q := atInstall A D x P E i
    let z := pairAtTime A T x d E S u v
    let z' := ⟪nameFrom nums outs u,nameFrom nums outs v⟫
    ¬Outside A.w (zget outs i) z' ∧ ConsistentAt b c n S q z ∧
      Job.Agrees (bit b 11 c n S q z) (bit b 12 c n S q z)
        (A.rows.pos.holds W ⟪zget outs i,z'⟫) (A.rows.neg.holds W ⟪zget outs i,z'⟫)

theorem joint_read (seqData : Serial A N s m l D b T x r d)
    (req : RequestsAt N s m D P) (sol : Realization A s m D b T x r d P E) :
    ∃ nums outs, Joint A s m D b T x d P E nums outs := by
  obtain ⟨nums,outs,arrays⟩ := final_names A s m T x d E
  have run := sol.full.1
  refine ⟨nums,outs,arrays,?_,?_,?_,?_⟩
  · intro k hk
    rw [arrays.1 k hk]
    exact send_number A (input_edge A seqData le_rfl) (seqData.nums k hk)
  · intro i hi
    rw [arrays.2 i hi]
    exact (output_level A seqData req run hi le_rfl).1
  · intro i k ik km
    rw [arrays.2 i (ik.trans km),arrays.2 k km]
    exact ordered_outputs A seqData req run ik km le_rfl
  intro i hi u v hu hv
  have ans := sol.readings i m hi le_rfl u v hu hv
  simp only [arrays.2 i hi,from_eq A arrays hi.le hu,from_eq A arrays hi.le hv]
  exact ⟨ans.1,ans.2.2.1,ans.2.2.2.2.2⟩

/-- The choice of trial precedes the request list. All deadlines,
indices and arrays are internal to the same model of PA. -/
theorem joint_in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N s m floor l : V) :
    ∃ (A : Trial V) (D b T x r d : V), A.rel = R ∧ floor ≤ A.h ∧
      Serial A N s m l D b T x r d ∧
      (∃ Z, Chain A.t A.h (cost A.h+1+l) (pastAt A.h x m) Z) ∧
      ∀ P, RequestsAt N s m D P → ∃ E nums outs,
        Realization A s m D b T x r d P E ∧ Joint A s m D b T x d P E nums outs := by
  obtain ⟨M,D,b,T,x,r,d,eq,high,seqData,tail,go⟩ := named_in_model model R ar N s m floor l
  refine ⟨M,D,b,T,x,r,d,eq,high,seqData,tail,?_⟩
  intro P req
  obtain ⟨E,sol⟩ := go P req
  obtain ⟨nums,outs,all⟩ := joint_read M seqData req sol
  exact ⟨E,nums,outs,sol,all⟩

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
