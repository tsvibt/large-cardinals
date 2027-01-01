module

public import Cardinals.Triples.HistoryPrefix

/-!
# Realizing all parameters of the next request in the original PA model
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

theorem resolve_exists (seqData : Serial A N s m l D b T x r d)
    (req : RequestsAt N s m D P) (hi : i < m) (old : Executed A D T x r d P i E)
    (hz : validRef s i z) :
    ∃ u, resolve A T x d E i z u ∧ usable A (pastAt A.h x i) u := by
  rcases hz with ⟨eq,lt⟩ | ⟨ne,lt⟩
  · have num := send_number A (input_edge A seqData hi.le) (seqData.nums _ lt)
    exact ⟨passLabel A T (pastAt A.h x i) (zget d (π₂ z)),⟨fun _ => rfl,fun no => (no eq).elim⟩,num.1,num.2.1⟩
  have prev := old _ lt
  have good := old_record A seqData lt hi.le (req _ (lt.trans hi)).1 prev.1
  refine ⟨passLabel A (putAt A.h x (π₂ z)) (pastAt A.h x i) (labelOf E (π₂ z)),
    ⟨fun eq => (ne eq).elim,fun _ => rfl⟩,?_⟩
  rw [prev.2.1]
  exact good

theorem realize_next (seqData : Serial A N s m l D b T x r d)
    (req : RequestsAt N s m D P) (hi : i < m) (old : Executed A D T x r d P i E) :
    ∃ q, readyAt A D (pastAt A.h x i) (depthOf P i) q ∧ linked A T x d P E i q D := by
  have := resolve_def A T x d
  have := refAt_def P
  have := usable_def A
  have ar : ℒₒᵣ-relation[V] (fun j u =>
      resolve A T x d E i (refAt P i j) u ∧ usable A (pastAt A.h x i) u) := by
    apply Definable.and
    · apply DefinableRel₄.comp (P := resolve A T x d)
      · infer_instance
      · infer_instance
      · apply DefinableFunction₂.comp (F := refAt P) <;> infer_instance
      infer_instance
    apply DefinableRel.comp (P := usable A) <;> infer_instance
  obtain ⟨G,hG⟩ := array_choice (n := width D (depthOf P i)) ar
    (fun j hj => resolve_exists A seqData req hi old ((req i hi).2 j hj))
  obtain ⟨q,last,each⟩ := from_array G (width D (depthOf P i)) 0
  refine ⟨q,⟨⟨last,?_⟩,?_⟩,?_⟩
  · intro j hj
    rw [each j hj,add_zero]
    exact (hG j hj).2.1
  · intro j hj
    rw [each j hj,add_zero]
    exact (hG j hj).2.2
  intro j hj
  rw [each j hj,add_zero]
  exact (hG j hj).1

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
