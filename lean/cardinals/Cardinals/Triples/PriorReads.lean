module

public import Cardinals.Triples.PriorEffect

/-!
# One record answers all qualified pairs on the same columns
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

def later (T W a z : V) :=
  ⟪A.L.extend (point A.t T 0) (point A.t W 0) a,
    A.K.extend (point A.t T 0) (point A.t W 0) z⟫

def RecordsBits (b c n T W q a : V) :=
  A.L.valid (point A.t T 0) a ∧ A.E.holds T a ∧
  ¬leq A.w (π₁ a) (base A.w) ∧ ¬leq A.w (boundary a) (base A.w) ∧
  A.L.valid (point A.t W 0) (A.L.extend (point A.t T 0) (point A.t W 0) a) ∧
  A.E.holds W (A.L.extend (point A.t T 0) (point A.t W 0) a) ∧
  ∀ z, A.K.valid (point A.t T 0) z → A.E.holds T (π₁ z) → A.E.holds T (π₂ z) →
    ¬Outside A.w a z →
    (bit b 11 c n T q z → ¬A.rows.pos.K.holds T ⟪a,z⟫) ∧
    (bit b 12 c n T q z → ¬A.rows.pos.holds T ⟪a,z⟫) ∧
    Job.Agrees (bit b 11 c n T q z) (bit b 12 c n T q z)
      (A.rows.pos.holds W (later A T W a z)) (A.rows.neg.holds W (later A T W a z))

theorem records {Y : Signs (domain A.L (width D (n+1+1))) (rankAt b c)}
    (out : PairAt (compile b) b c (n+1+1) 11 12 Y)
    (ri : rankAt b c ≤ i) (six : 5+1 ≤ i) (high : i+1+1 < A.h)
    (av : Available A.t A.H A.h A.B T)
    (path : Chain A.t A.h (cost A.h+1) T W) (tail : Chain A.t A.h (cost A.h+1) W Z)
    (hq : (par A D n).valid (point A.t T 0) q)
    (placed : (task A Y ri six high).Deployed (cost A.h) T q a) :
    RecordsBits A b c n T W q a := by
  let P := task A Y ri six high
  have valid : A.L.valid (point A.t T 0) a := placed.1.1
  have good := A.L.extend_valid valid (A.t.table.le_of_lt (path.edge.sep zero_le zero_le))
    path.target.start
  have full := A.E.pass path.edge A.high av.start valid placed.1.2.1
  refine ⟨valid,placed.1.2.1,placed.1.2.2.1,placed.1.2.2.2.1,good,full,?_⟩
  intro z hz l rgt lo
  have signs := effect A out ri six high path.source hq hz l rgt
  have ex := P.exclusions placed.1 path hz l rgt lo
  have read := P.delivery placed path tail hz l rgt lo
  exact ⟨fun h => ex.1 (signs.1 h),fun h => ex.2 (signs.2 h),
    fun h => read.1 (signs.1 h),fun h => read.2 (signs.2 h)⟩

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
