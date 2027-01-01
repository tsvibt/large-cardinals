module

public import Cardinals.Triples.HistoryJoint

/-!
# Re-evaluation on the same names at the common column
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

def lastTuple (D x P E i m : V) :=
  moveOld A D (putAt A.h x i) (pastAt A.h x m) (depthOf P i) (atInstall A D x P E i)

theorem final_parameters (seqData : Serial A N s m l D b T x r d)
    (req : RequestsAt N s m D P) (sol : Realization A s m D b T x r d P E)
    (arr : FinalNames A s m T x d E nums outs)
    (hi : i < m) (hk : k < width D (depthOf P i)) :
    item (lastTuple A D x P E i m) k = nameFrom nums outs (refAt P i k) := by
  have hz := (req _ hi).2 _ hk
  unfold lastTuple moveOld par
  rw [extend_item A.L _ _ _ hk,sol.parameters i hi k hk,from_eq A arr hi.le hz]
  exact query_pass A seqData req sol.full.1 hi le_rfl hz

theorem last_retained (seqData : Serial A N s m l D b T x r d)
    (req : RequestsAt N s m D P) (run : Executed A D T x r d P m E)
    (arr : FinalNames A s m T x d E nums outs)
    (hi : i < m) :
    readyAt A D (pastAt A.h x m) (depthOf P i) (lastTuple A D x P E i m) ∧
    usable A (pastAt A.h x m) (zget outs i) ∧
    Durable A D b (formulaOf P i) (depthOf P i) (pastAt A.h x m)
      (lastTuple A D x P E i m) (zget outs i) := by
  have step := run i hi
  have law := (seqData.cuts i hi _ _ (req i hi).1 _ step.1).2
  have edge := reuse_edge A seqData hi le_rfl
  have first := (seqData.stage i hi).2.2.2.2.1
  have av := (seqData.stage i hi).2.2.1
  have valid : (par A D (depthOf P i)).valid (point A.t (putAt A.h x i) 0)
      (atInstall A D x P E i) :=
    (par A D (depthOf P i)).extend_valid step.1.1
      (A.t.table.le_of_lt (first.sep zero_le zero_le)) first.target.start
  have full := (qual A D (depthOf P i)).pass first A.high (seqData.stage i hi).2.1.start
    step.1.1 step.1.2
  have old := (at_put A seqData hi req run).1
  rw [arr.2 i hi]
  refine ⟨⟨(par A D (depthOf P i)).extend_valid valid
    (A.t.table.le_of_lt (edge.sep zero_le zero_le)) edge.target.start,
    (qual A D (depthOf P i)).pass edge A.high av.start valid full⟩,
    send_usable A av edge old,?_⟩
  refine record_pass A (q := atInstall A D x P E i) (a := labelOf E i) ?_ valid old.1 av edge
  rw [step.2.1]
  exact law

theorem at_image (seqData : Serial A N s m l D b T x r d)
    (req : RequestsAt N s m D P) (run : Executed A D T x r d P m E)
    (arr : FinalNames A s m T x d E nums outs)
    (hi : i < m) (dst : Column A.t A.h W)
    (g : Action A.t (point A.t A.B A.H)) (go : g.Sends A.h (pastAt A.h x m) W) :
    let X := point A.t (pastAt A.h x m) 0
    let Y := point A.t W 0
    Stable A b (formulaOf P i) (depthOf P i) W
      ((par A D (depthOf P i)).push g X Y (lastTuple A D x P E i m))
      (A.L.push g X Y (zget outs i)) := by
  have saved := last_retained A seqData req run arr hi
  exact read_after A saved.2.2 dst g (.exact_image go)

theorem at_last (seqData : Serial A N s m l D b T x r d)
    (req : RequestsAt N s m D P) (run : Executed A D T x r d P m E)
    (arr : FinalNames A s m T x d E nums outs) (hi : i < m) :
    Stable A b (formulaOf P i) (depthOf P i) (pastAt A.h x m)
      (lastTuple A D x P E i m) (zget outs i) := by
  have saved := last_retained A seqData req run arr hi
  exact record_read A saved.2.2 saved.1.1 saved.2.1.1 (reuse_edge A seqData hi le_rfl).target

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
