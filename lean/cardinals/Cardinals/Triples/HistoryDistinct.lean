module

public import Cardinals.Triples.HistoryRead

/-!
# Distinct earlier outputs remain in strict order at the common reading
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

def output (x E i j : V) :=
  passLabel A (putAt A.h x i) (pastAt A.h x j) (labelOf E i)

theorem output_level (seqData : Serial A N s m l D b T x r d)
    (req : RequestsAt N s m D P) (run : Executed A D T x r d P m E)
    (ij : i < j) (jm : j ≤ m) :
    usable A (pastAt A.h x j) (output A x E i j) ∧
      level A.w (coord A.t (pastAt A.h x i) 5) (π₁ (output A x E i j)) := by
  have hi := ij.trans_le jm
  obtain ⟨ok,mark,_⟩ := at_put A seqData hi req run
  have edge := reuse_edge A seqData ij jm
  have moved := send_usable A (seqData.stage i hi).2.2.1 edge ok
  have same := top_pass A ok.1 edge
  have h := (point A.t (pastAt A.h x i) 5).property
  have ha := top_mem A ok.1
  have hm := top_mem A moved.1
  exact ⟨moved,(A.t.2.2.2 _ h _ ha _ hm).2 mark.1.1 same.2,
    (A.t.2.2.2 _ hm _ ha _ h).2 same.1 mark.1.2⟩

theorem ordered_outputs (seqData : Serial A N s m l D b T x r d)
    (req : RequestsAt N s m D P) (run : Executed A D T x r d P m E)
    (ik : i < k) (kj : k < j) (jm : j ≤ m) :
    ¬leq A.w (π₁ (output A x E k j)) (π₁ (output A x E i j)) := by
  obtain ⟨a,ha⟩ := output_level A seqData req run (ik.trans kj) jm
  obtain ⟨b',hb⟩ := output_level A seqData req run kj jm
  have edge : Edge A.t A.h (pastAt A.h x i) (pastAt A.h x k) :=
    seqData.path.2 _ _ ((before_site A.h i).trans (earlier A.h ik))
      (inside A.h l (kj.le.trans jm))
  have rank := (lt_add_one (5 : V)).le.trans A.high
  let u := point A.t (pastAt A.h x i) 5
  let v := point A.t (pastAt A.h x k) 5
  have lo := top_mem A a.1
  have hi := top_mem A b'.1
  intro bad
  exact edge.sep rank rank ((A.t.rep.le v u).mp
    ((A.t.2.2.2 _ v.property _ hi _ u.property).2 hb.1
      ((A.t.2.2.2 _ hi _ lo _ u.property).2 bad ha.2)))

theorem distinct_outputs (seqData : Serial A N s m l D b T x r d)
    (req : RequestsAt N s m D P) (run : Executed A D T x r d P m E)
    (ik : i < k) (kj : k < j) (jm : j ≤ m) :
    output A x E i j ≠ output A x E k j := by
  have mem := top_mem A (output_level A seqData req run kj jm).1.1
  intro eq
  have no := ordered_outputs A seqData req run ik kj jm
  rw [eq] at no
  exact no (A.t.2.1 _ mem).2.2

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
