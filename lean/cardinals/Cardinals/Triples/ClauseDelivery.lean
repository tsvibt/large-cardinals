module

public import Cardinals.Triples.ClauseTruth

/-!
# From a retained row to the predecessor relation on names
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
theorem Seen.delivery (seen : Seen P N s D b F₀) {Q : Condition V m s}
    (run : Realizes R N Q A D b F₀) (room : probesFit N)
    (law : RecordsBits A b c n F₀.col U q (zget F₀.names y))
    (path : Chain A.t A.h (cost A.h+1) F₀.col U)
    (hz : A.Number F₀.col 0 (zget F₀.names 0)) (hj : j < s) (hy : y < s)
    (low : ¬leq A.w (boundary (zget F₀.names y)) (π₁ (zget F₀.names j))) :
    let z := ⟪zget F₀.names 0,zget F₀.names j⟫
    (bit b 11 c n F₀.col q z → interp P 1 j y) ∧
    (bit b 12 c n F₀.col q z → ¬interp P 1 j y) := by
  let z := ⟪zget F₀.names 0,zget F₀.names j⟫
  have valid := (A.L.prod_valid A.L (point A.t F₀.col 0) _ _).mpr ⟨hz.1,(run.names j hj).1⟩
  have ok : ¬Outside A.w (zget F₀.names y) z := by
    simp only [Outside,z,pi₁_pair,pi₂_pair,hz.2.2.1]
    exact fun bad => bad.elim law.2.2.2.1 low
  have agree := law.2.2.2.2.2.2 z valid (by rw [pi₁_pair]; exact hz.2.1)
    (by rw [pi₂_pair]; exact (run.names j hj).2) ok
  have pos : π₁ (π₂ ⟪zget F₀.names j,zget F₀.names y⟫) ≠ base A.w := by
    rw [pi₂_pair]
    intro eq
    apply law.2.2.1
    rw [eq,← A.hb]
    exact (A.t.rep.le _ _).mpr (A.t.table.le_refl _)
  have zero : Cell.zeroCode A.t 5 A.B A.H A.hb (plain V) A.h F₀.col (zget F₀.names 0) :=
    ⟨hz.1,hz.2.2⟩
  have pred := Cell.reads_at A.t 5 A.B A.H A.hb (plain V) A.h pos zero
  simp only [Cell.atZero,pi₁_pair,pi₂_pair] at pred
  have yes : interp P 1 j y ↔ A.other.pos.holds F₀.col ⟪zget F₀.names j,zget F₀.names y⟫ := by
    simpa [rawAtom,dispatch,Tuples.side] using seen.read_pair run room (binary_rel (.inr rfl)) hj hy
  have no : ¬interp P 1 j y ↔ A.other.neg.holds F₀.col ⟪zget F₀.names j,zget F₀.names y⟫ := by
    simpa [dispatch,Tuples.side] using seen.negative_pair run room (binary_rel (.inr rfl)) hj hy
  constructor
  · intro hit
    by_contra miss
    have neg : A.rows.neg.holds F₀.col ⟪zget F₀.names y,z⟫ := pred.2.mp (no.mp miss)
    have later := A.rows.neg.pass path.edge A.two_lt.le run.av.start
      ((A.L.prod_valid A.K _ _ _).mpr ⟨law.1,valid⟩) neg
    rw [Slots.prod_extend] at later
    exact (agree.2.2.1 hit).2 later
  exact fun hit bad => agree.2.1 hit (pred.1.mp (yes.mp bad))

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
