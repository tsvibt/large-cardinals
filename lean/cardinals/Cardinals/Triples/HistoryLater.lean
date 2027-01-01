module

public import Cardinals.Triples.HistoryQuery

/-!
# The strict range check persists when all names are read together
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

theorem lower_pass (ha : A.L.valid (point A.t T 0) a)
    (hu : A.L.valid (point A.t T 0) u)
    (lo : ¬leq A.w (boundary a) (π₁ u)) (edge : Edge A.t A.h T U) :
    ¬leq A.w (boundary (passLabel A T U a)) (π₁ (passLabel A T U u)) := by
  let j := Action.unit A.t (point A.t A.B A.H)
  have coh := (raw A).ordered.coherent A.t ha
  let I : Labels (carrier A.w) := ⟨boundary a,coh.1⟩
  have le := A.t.table.le_of_lt (edge.sep zero_le zero_le)
  have live := live_of A.hb j (x := point A.t T 0) (y := point A.t U 0)
    (by simpa only [j,Action.unit_apply] using le) edge.target.start
  have eq : level A.w (boundary (passLabel A T U a)) (zget (code A.w j.length j.code) I) :=
    (coh.2 _ _ live).1
  rw [eval_action j I] at eq
  have same : level A.w (boundary (passLabel A T U a)) (boundary a) := by
    simpa only [j,Action.unit_apply] using eq
  have nextA := A.L.extend_valid ha le edge.target.start
  have nextU := A.L.extend_valid hu le edge.target.start
  have mem := ((raw A).ordered.coherent A.t nextA).1
  intro bad
  exact lo ((A.t.2.2.2 _ coh.1 _ mem _ (top_mem A hu)).2 same.2
    ((A.t.2.2.2 _ mem _ (top_mem A nextU) _ (top_mem A hu)).2 bad (top_pass A hu edge).1))

theorem common_lower (seqData : Serial A N s m l D b T x r d)
    (req : RequestsAt N s m D P) (run : Executed A D T x r d P m E)
    (ij : i < j) (jm : j ≤ m) (hu : validRef s i u) :
    ¬leq A.w (boundary (passLabel A (putAt A.h x i) (pastAt A.h x j) (labelOf E i)))
      (π₁ (nameAt A T x d E (pastAt A.h x j) u)) := by
  have hi := ij.trans_le jm
  obtain ⟨good,lo⟩ := query_ok A seqData req run hi hu
  have low := lower_pass A (at_put A seqData hi req run).1.1 good.1 lo (reuse_edge A seqData ij jm)
  rwa [query_pass A seqData req run ij jm hu] at low

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
