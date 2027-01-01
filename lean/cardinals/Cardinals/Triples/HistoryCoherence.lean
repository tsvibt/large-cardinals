module

public import Cardinals.Triples.HistoryNames

/-!
# Direct transport agrees with successive changes of column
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

theorem pass_twice (ha : A.L.valid (point A.t S 0) a)
    (p : Edge A.t A.h S U) (q : Edge A.t A.h U W) :
    passLabel A U W (passLabel A S U a) = passLabel A S W a := by
  let j := Action.unit A.t (point A.t A.B A.H)
  have le := A.t.table.le_of_lt (p.sep zero_le zero_le)
  exact A.L.extend_push j ha (by simpa only [j,Action.unit_apply] using le)
    p.target.start (A.t.table.le_of_lt (q.sep zero_le zero_le)) q.target.start

theorem name_pass (seqData : Serial A N s m l D b T x r d)
    (req : RequestsAt N s m D P) (run : Executed A D T x r d P m E)
    (hi : i < m) (hz : validRef s i z) (initial : Edge A.t A.h T S)
    (past : ∀ k < i, Edge A.t A.h (putAt A.h x k) S)
    (next : Edge A.t A.h S W) :
    passLabel A S W (nameAt A T x d E S z) = nameAt A T x d E W z := by
  unfold nameAt
  rcases hz with ⟨eq,small⟩ | ⟨ne,lt⟩
  · rw [ite_eq_left eq,ite_eq_left eq]
    exact pass_twice A (seqData.nums _ small).1 initial next
  rw [ite_eq_right ne,ite_eq_right ne]
  exact pass_twice A (at_put A seqData (lt.trans hi) req run).1.1 (past _ lt) next

def atInstall (D x P E i : V) :=
  moveOld A D (pastAt A.h x i) (putAt A.h x i) (depthOf P i) (tupleOf E i)

theorem installed_param (seqData : Serial A N s m l D b T x r d)
    (req : RequestsAt N s m D P) (run : Executed A D T x r d P m E)
    (hi : i < m) (hk : k < width D (depthOf P i)) :
    item (atInstall A D x P E i) k =
      nameAt A T x d E (putAt A.h x i) (refAt P i k) := by
  unfold atInstall moveOld par
  rw [extend_item A.L _ _ _ hk,named_param A run hi hk]
  exact name_pass A seqData req run hi ((req i hi).2 k hk)
    (input_edge A seqData hi.le) (fun _ lt => reuse_edge A seqData lt hi.le)
    (seqData.stage i hi).2.2.2.2.1

theorem query_pass (seqData : Serial A N s m l D b T x r d)
    (req : RequestsAt N s m D P) (run : Executed A D T x r d P m E)
    (ij : i < j) (jm : j ≤ m) (hz : validRef s i z) :
    passLabel A (putAt A.h x i) (pastAt A.h x j)
      (nameAt A T x d E (putAt A.h x i) z) = nameAt A T x d E (pastAt A.h x j) z := by
  have hi := ij.trans_le jm
  have into := (seqData.stage i hi).2.2.2.2.1
  exact name_pass A seqData req run hi hz ((input_edge A seqData hi.le).trans into)
    (fun _ lt => (reuse_edge A seqData lt hi.le).trans into) (reuse_edge A seqData ij jm)

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
