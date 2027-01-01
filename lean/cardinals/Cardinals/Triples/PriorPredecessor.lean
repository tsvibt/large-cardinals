module

public import Cardinals.Triples.PriorRelation

/-!
# Increasing both the reading label and its lower input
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

theorem improve_row (e : Better x a d) (tag : i = 2 ∨ i = 3)
    (hit : Answer w a i q) : Answer w d i q := by
  have same : Outside w a (π₂ (π₂ q)) ↔ Outside w d (π₂ (π₂ q)) := by
    rw [Outside,Outside,boundary,boundary,e.field le_rfl]
  rcases hit with ⟨out,bit⟩ | ⟨low,yes⟩
  · exact .inl ⟨same.mp out,bit⟩
  exact .inr ⟨mt same.mpr low,e.2.2 _ (by rw [pi₁_pair]; exact tag) yes⟩

theorem improve (col : Column A.t (1+1) S) (ha : A.K.valid (point A.t S 0) a)
    (hd : A.K.valid (point A.t S 0) d) (e : (pairs (rel A)).rel (point A.t S 0) a d)
    (hz : A.L.valid (point A.t S 0) z) (tag : i = 2 ∨ i = 3)
    (hit : Filter.observes A.t i S (Cell.atZero a z)) :
    Filter.observes A.t i S (Cell.atZero d z) := by
  simp only [Filter.observes,Cell.atZero,pi₁_pair,pi₂_pair] at hit ⊢
  have h := (raw A).improve A.t A.hb tag col.start ha.2 hz ha.1 hz hd.1
    (self A _ _) e.1 _ _ hit
  exact improve_row (better A col ha.2 hd.2 e.2) tag h

theorem second : A.other.Increasing (pairs (rel A)) := by
  constructor
  · intro S a d col ha hd e hit
    have same := (better A col ha.2 hd.2 e.2).1
    rcases hit with ⟨lo,n⟩ | ⟨hi,z,hz,v⟩
    · exact .inl ⟨same.symm.trans lo,(numbers A col ha hd e).2.mp n⟩
    exact .inr ⟨fun low => hi (same.trans low),z,hz,
      improve A col ha hd e hz.1 (i := 2) (.inl rfl) v⟩
  intro S a d col ha hd e hit
  have same := (better A col ha.2 hd.2 e.2).1
  rcases hit with ⟨lo,n⟩ | ⟨hi,z,hz,v⟩
  · exact .inl ⟨same.symm.trans lo,(not_congr (numbers A col ha hd e).2).mp n⟩
  exact .inr ⟨fun low => hi (same.trans low),z,hz,
    improve A col ha hd e hz.1 (i := 3) (.inr rfl) v⟩

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
