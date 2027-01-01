module

public import Cardinals.Triples.PriorPack

/-!
# Changing labels by inclusion at all slots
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

abbrev raw := (Ground.policy A.t A.H A.B (Cell.policy A.t 5 A.B A.H A.hb (plain V) A.h)).restricted
abbrev rel : Comparison A.L := (raw A).ordered.signed.comparison A.t A.hb

theorem arith : ℒₒᵣ-relation₃ (rel A).rel := (raw A).ordered.signed.comparison_arith A.t A.hb

theorem self (x a : V) : (rel A).rel x a a := by
  intro _ _ _ _ _ _
  exact ⟨rfl,fun _ _ => Iff.rfl,fun _ _ h => h⟩

theorem better (col : Column A.t (1+1) S) (ha : A.L.valid (point A.t S 0) a)
    (hd : A.L.valid (point A.t S 0) d) (e : (rel A).rel (point A.t S 0) a d) :
    Better (coord A.t S 0) a d :=
  allSlots_here A.L Better ha hd col.start e

theorem numbers (col : Column A.t (1+1) S) (ha : A.K.valid (point A.t S 0) a)
    (hd : A.K.valid (point A.t S 0) d) (e : (pairs (rel A)).rel (point A.t S 0) a d) :
    (A.truth a ↔ A.truth d) ∧ (Cell.smaller A.w a ↔ Cell.smaller A.w d) := by
  have l := better A col ha.1 hd.1 e.1
  have rgt := better A col ha.2 hd.2 e.2
  simp only [Trial.truth,Cell.arithmetic,Cell.smaller,l.1,rgt.1,l.field Syntax.lt4.le,
    rgt.field Syntax.lt4.le,iff_self,and_self]

theorem first : A.signs.Increasing (pairs (rel A)) := by
  constructor
  · intro _ _ _ col ha hd e hit
    exact (numbers A col ha hd e).1.mp hit
  intro _ _ _ col ha hd e hit
  exact (not_congr (numbers A col ha hd e).1).mp hit

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
