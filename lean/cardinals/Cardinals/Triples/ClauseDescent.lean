module

public import Cardinals.Triples.ClauseAddresses

/-!
# Predecessors stay below a record boundary
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}
variable {A : Trial V} {F₀ : Page V} {P : V → Prop}
    {R : V → V → Prop} {ar : ℒₒᵣ-relation R}
theorem Seen.descent (seen : Seen P N s D b F₀) {Q : Condition V m s}
    (run : Realizes R N Q A D b F₀) (room : probesFit N)
    (hz : A.Number F₀.col 0 (zget F₀.names 0)) (hj : j < s) (hy : y < s)
    (hit : interp P 1 j y) :
    let u := zget F₀.names j
    let v := zget F₀.names y
    (π₁ v = base A.w ∧ π₁ u = base A.w ∧ LabelsPA.fieldAt u 5 < LabelsPA.fieldAt v 5) ∨
      ¬leq A.w (boundary v) (π₁ u) := by
  have yes : A.other.pos.holds F₀.col ⟪zget F₀.names j,zget F₀.names y⟫ := by
    simpa [rawAtom,dispatch,Tuples.side] using
      (seen.read_pair run room (binary_rel (.inr rfl)) hj hy).mp hit
  by_cases h : π₁ (zget F₀.names y) = base A.w
  · have low : π₁ (π₂ ⟪zget F₀.names j,zget F₀.names y⟫) = base A.w := by
      rw [pi₂_pair]; exact h
    have lt := (Cell.numerical A.t 5 A.B A.H A.hb (plain V) A.h low).1.mp yes
    exact .inl ⟨h,by simpa [Cell.smaller] using lt⟩
  have pos : π₁ (π₂ ⟪zget F₀.names j,zget F₀.names y⟫) ≠ base A.w := by
    rw [pi₂_pair]; exact h
  have zero : Cell.zeroCode A.t 5 A.B A.H A.hb (plain V) A.h F₀.col (zget F₀.names 0) :=
    ⟨hz.1,hz.2.2⟩
  have row := (Cell.reads_at A.t 5 A.B A.H A.hb (plain V) A.h pos zero).1.mp yes
  change LabelsPA.Filter.observes A.t 2 F₀.col (Cell.atZero _ _) at row
  simp only [LabelsPA.Filter.observes,Cell.atZero,LabelsPA.Answer,Outside,pi₁_pair,pi₂_pair] at row
  rcases row with ⟨_,bad⟩ | ⟨lo,_⟩
  · exact ((Syntax.lt2 (V := V)).ne bad).elim
  exact .inr (fun bad => lo (.inr bad))

theorem Seen.downward (seen : Seen P N s D b F₀) {Q : Condition V m s}
    (run : Realizes R N Q A D b F₀) (room : probesFit N)
    (hz : A.Number F₀.col 0 (zget F₀.names 0)) (hj : j < s) (hy : y < s)
    (hit : interp P 1 j y) : leq A.w (π₁ (zget F₀.names j)) (π₁ (zget F₀.names y)) := by
  have ok := (run.names y hy).1
  have top := (raw A).upward A.t ok
  let X : Labels (carrier A.w) := ⟨_,top_mem A (run.names j hj).1⟩
  let Y : Labels (carrier A.w) := ⟨_,top_mem A ok⟩
  rcases seen.descent run room hz hj hy hit with ⟨baseY,baseX,_⟩ | low
  · rw [baseX,baseY,← A.hb]
    exact (A.t.rep.le _ _).mpr (A.t.table.le_refl _)
  apply (A.t.rep.le X Y).mpr
  apply A.t.table.le_of_lt
  intro bad
  exact low ((A.t.2.2.2 _ ((raw A).ordered.coherent A.t ok).1 _ Y.property _ X.property).2
    top.1 ((A.t.rep.le Y X).mpr bad))

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
