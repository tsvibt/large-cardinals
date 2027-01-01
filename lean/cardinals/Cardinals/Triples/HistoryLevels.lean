module

public import Cardinals.Triples.HistoryModel

/-!
# A prior record stays strictly below every subsequent boundary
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

theorem top_mem (ha : A.L.valid (point A.t T 0) a) : π₁ a ∈ carrier A.w :=
  (((raw A).ordered.signed.checked.valid_iff _ _ _).mp ha).2.1

theorem top_pass (ha : A.L.valid (point A.t T 0) a) (edge : Edge A.t A.h T U) :
    level A.w (π₁ (passLabel A T U a)) (π₁ a) := by
  let j := Action.unit A.t (point A.t A.B A.H)
  let I : Labels (carrier A.w) := ⟨π₁ a,top_mem A ha⟩
  have le : A.t.table.le (j.fn (point A.t T 0)) (point A.t U 0) := by
    rw [show j.fn (point A.t T 0) = point A.t T 0 from Action.unit_apply _ _ _]
    exact A.t.table.le_of_lt (edge.sep zero_le zero_le)
  have live := live_of A.hb j le edge.target.start
  have eq : level A.w (π₁ (passLabel A T U a)) (zget (code A.w j.length j.code) I) :=
    ((raw A).ordered.signed.stable A.t ha _ _ live).1
  rw [eval_action j I] at eq
  simpa only [j,Action.unit_apply] using eq

theorem strictly_below (topTie : marked A x j a) (bounds : marked A x i u)
    (lt : j < i) (hu : A.L.valid (point A.t U 0) u)
    (ha : A.L.valid (point A.t T 0) a) (edge : Edge A.t A.h T U) :
    ¬leq A.w (boundary u) (π₁ (passLabel A T U a)) := by
  have next := A.L.extend_valid ha (A.t.table.le_of_lt (edge.sep zero_le zero_le)) edge.target.start
  have top := top_pass A ha edge
  have reduced : leq A.w (π₁ (passLabel A T U a)) (coord A.t (pastAt A.h x j) 5) :=
    (A.t.2.2.2 _ (top_mem A next) _ (top_mem A ha) _
      (point A.t (pastAt A.h x j) 5).property).2 top.1 topTie.1.2
  intro bad
  apply bounds.2 j lt
  have inCarrier := ((raw A).ordered.coherent A.t hu).1
  exact (A.t.2.2.2 _ inCarrier _ (top_mem A next) _
    (point A.t (pastAt A.h x j) 5).property).2 bad reduced

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
