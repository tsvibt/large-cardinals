module

public import Cardinals.Triples.RetainExtend

/-!
# Use any two older outputs in a query of the new record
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

variable {P P' E G : V}

theorem read_added (extra : Added A D b P m T E c n q U P' G)
    (path : Chain A.t A.h (cost A.h+1) U W) (tail : Chain A.t A.h (cost A.h+1) W Z)
    (hi : i < m) (hj : j < m) :
    let a := labelOf G m
    let z := ⟪labelOf G i,labelOf G j⟫
    let p := moveOld A D T U n q
    ¬Outside A.w a z ∧
    (bit b 11 c n U p z → ¬A.rows.pos.K.holds U ⟪a,z⟫) ∧
    (bit b 12 c n U p z → ¬A.rows.pos.holds U ⟪a,z⟫) ∧
    Job.Agrees (bit b 11 c n U p z) (bit b 12 c n U p z)
      (A.rows.pos.holds W (later A U W a z)) (A.rows.neg.holds W (later A U W a z)) := by
  have now := ledger_read A extra.current (lt_add_one m) path tail
  rw [extra.formula,extra.depth,extra.params] at now
  have left := (extra.current i (hi.trans (lt_add_one m))).2.1
  have right := (extra.current j (hj.trans (lt_add_one m))).2.1
  have ok := (A.L.prod_valid A.L (point A.t U 0) _ _).mpr ⟨left.1,right.1⟩
  have lo : ¬Outside A.w (labelOf G m) ⟪labelOf G i,labelOf G j⟫ := by
    simp only [Outside,pi₁_pair,pi₂_pair]
    exact fun h => h.elim (extra.includes i hi) (extra.includes j hj)
  exact ⟨lo,now.2.2.2.2.2.2 _ ok (by rw [pi₁_pair]; exact left.2)
    (by rw [pi₂_pair]; exact right.2) lo⟩

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
