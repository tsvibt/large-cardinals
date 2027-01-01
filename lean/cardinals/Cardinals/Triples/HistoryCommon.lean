module

public import Cardinals.Triples.HistoryExecute

/-!
# Reading every earlier record at any later parameter column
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

/-- Keep the last observation path, replacing just its first edge.
This gives the same length from every earlier installation. -/
theorem common_path (seqData : Serial A N s m l D b T x r d)
    (ij : i < j) (jm : j ≤ m) :
    Chain A.t A.h (cost A.h+1) (putAt A.h x i) (pastAt A.h x j) ∧
      ∃ Z, Chain A.t A.h (cost A.h+1) (pastAt A.h x j) Z := by
  rcases zero_or_succ j with rfl | ⟨k,rfl⟩
  · exact (ij.not_ge zero_le).elim
  have km := lt_iff_succ_le.mpr jm
  have st := seqData.stage k km
  have path := st.2.2.2.2.2.1
  refine ⟨?_,st.2.2.2.2.2.2.1⟩
  rcases (lt_succ_iff_le.mp ij).lt_or_eq with lt | rfl
  · have across := (reuse_edge A seqData lt km.le).trans st.2.2.2.2.1
    obtain ⟨_,edge,tail⟩ := path.split
    exact Chain.cons (across.trans edge) tail
  exact path

theorem common_record (seqData : Serial A N s m l D b T x r d)
    (ij : i < j) (jm : j ≤ m) (ok : allowedCode N c n)
    (good : readyAt A D (pastAt A.h x i) n q) :
    RecordsBits A b c n (putAt A.h x i) (pastAt A.h x j)
      (moveOld A D (pastAt A.h x i) (putAt A.h x i) n q) (zget (zget r i) ⟪c,n,q⟫) := by
  obtain ⟨path,Z,tail⟩ := common_path A seqData ij jm
  exact seqData.records i (ij.trans_le jm) c n ok.1 ok.2 q good.1 good.2 _ Z path tail

def answersAt (D b x P E i j : V) :=
  RecordsBits A b (formulaOf P i) (depthOf P i) (putAt A.h x i) (pastAt A.h x j)
    (moveOld A D (pastAt A.h x i) (putAt A.h x i) (depthOf P i) (tupleOf E i))
    (labelOf E i)

theorem simultaneous (seqData : Serial A N s m l D b T x r d)
    (req : RequestsAt N s m D P) (run : Executed A D T x r d P m E)
    (ij : i < j) (jm : j ≤ m) : answersAt A D b x P E i j := by
  have im := ij.trans_le jm
  have step := run i im
  unfold answersAt
  rw [step.2.1]
  exact common_record A seqData ij jm (req i im).1 step.1

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
