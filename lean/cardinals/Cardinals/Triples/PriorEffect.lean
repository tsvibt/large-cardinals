module

public import Cardinals.Triples.PriorDirect

/-!
# Link the unguarded compiled bits to the guarded program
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

def bit (b j c n T q z : V) := bitAt b j ⟪c,n+1+1,T,appendPair ⟪q,z⟫⟫

theorem effect {Y : Signs (domain A.L (width D (n+1+1))) (rankAt b c)}
    (out : PairAt (compile b) b c (n+1+1) 11 12 Y)
    (ri : rankAt b c ≤ i) (six : 5+1 ≤ i) (high : i+1+1 < A.h)
    (col : Column A.t A.h T) (hq : (par A D n).valid (point A.t T 0) q)
    (hz : A.K.valid (point A.t T 0) z)
    (l : A.E.holds T (π₁ z)) (rgt : A.E.holds T (π₂ z)) :
    let P := task A Y ri six high
    (bit b 11 c n T q z → P.Y.pos.holds T ⟪q,z⟫) ∧
    (bit b 12 c n T q z → P.Y.neg.holds T ⟪q,z⟫) := by
  have ha := ((par A D n).prod_valid A.K _ _ _).mpr ⟨hq,hz⟩
  have guard : (gate A D n).holds T ⟪q,z⟫ := by
    change (two A).holds T (π₁ (π₂ ⟪q,z⟫)) ∧ (two A).holds T (π₂ (π₂ ⟪q,z⟫))
    rw [pi₂_pair]
    exact ⟨l.2,rgt.2⟩
  let P := appendSlots A.L D n
  have yes := under_guard (Y := (P.signs Y).raise ri) (E := (gate A D n).raise six)
    (col.truncate high.le) ha guard
  have short := col.truncate (ri.trans ((lt_add_one i).le.trans
    ((lt_add_one _).le.trans high.le)))
  have good := P.valid _ _ ha
  have a : bit b 11 c n T q z ↔ Y.pos.holds T (P.fn ⟪q,z⟫) := by
    simp only [bit,bitAt,pi₁_pair,pi₂_pair]
    exact out.1.2.2.2 short good
  have d : bit b 12 c n T q z ↔ Y.neg.holds T (P.fn ⟪q,z⟫) := by
    simp only [bit,bitAt,pi₁_pair,pi₂_pair]
    exact out.2.2.2.2 short good
  exact ⟨fun h => yes.1 (a.mp h),fun h => yes.2 (d.mp h)⟩

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
