module

public import Cardinals.Triples.HistoryLevels

/-!
# Numerical and record names on a shared history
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

/-- Name zero in the tag position denotes a numeral. Every other tag
denotes the output of a particular earlier request. -/
def nameAt (T x d E S z : V) : V := open Classical in
  if π₁ z = 0 then passLabel A T S (zget d (π₂ z))
  else passLabel A (putAt A.h x (π₂ z)) S (labelOf E (π₂ z))

theorem named_param (run : Executed A D T x r d P m E)
    (hi : i < m) (hk : k < width D (depthOf P i)) :
    item (tupleOf E i) k = nameAt A T x d E (pastAt A.h x i) (refAt P i k) := by
  have eq := (run i hi).2.2 k hk
  unfold nameAt
  split
  · rename_i h; exact eq.1 h
  · rename_i h; exact eq.2 h

theorem at_put (seqData : Serial A N s m l D b T x r d) (hi : i < m)
    (req : RequestsAt N s m D P) (run : Executed A D T x r d P m E) :
    usable A (putAt A.h x i) (labelOf E i) ∧ marked A x i (labelOf E i) ∧
      ¬leq A.w (boundary (labelOf E i)) (base A.w) := by
  have step := run i hi
  have codeOk := (req i hi).1
  have recT := read_record A seqData hi codeOk step.1
  have mark := seqData.cuts i hi _ _ codeOk _ step.1
  rw [step.2.1]
  exact ⟨⟨recT.1,recT.2.1⟩,mark.1,recT.2.2.2.1⟩

theorem query_ok (seqData : Serial A N s m l D b T x r d)
    (req : RequestsAt N s m D P) (run : Executed A D T x r d P m E)
    (hi : i < m) (hz : validRef s i z) :
    let u := nameAt A T x d E (putAt A.h x i) z
    usable A (putAt A.h x i) u ∧ ¬leq A.w (boundary (labelOf E i)) (π₁ u) := by
  obtain ⟨curr,bounds,high⟩ := at_put A seqData hi req run
  have last := (seqData.stage i hi).2.2.2.2.1
  unfold nameAt
  rcases hz with ⟨eq,small⟩ | ⟨ne,lt⟩
  · rw [ite_eq_left eq]
    have e := (input_edge A seqData hi.le).trans last
    have num := send_number A e (seqData.nums _ small)
    refine ⟨⟨num.1,num.2.1⟩,?_⟩
    rw [num.2.2.1]
    exact high
  rw [ite_eq_right ne]
  obtain ⟨old,topTie,_⟩ := at_put A seqData (lt.trans hi) req run
  have edge := (reuse_edge A seqData lt hi.le).trans last
  exact ⟨send_usable A (seqData.stage _ (lt.trans hi)).2.2.1 edge old,
    strictly_below A topTie bounds lt curr.1 old.1 edge⟩

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
