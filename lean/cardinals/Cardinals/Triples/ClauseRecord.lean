module

public import Cardinals.Triples.ClauseDescent

/-!
# A saved predicate agrees exactly with membership below its cutoff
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
def evaluate (P : V → Prop) (c n I j : V) :=
  P ⟪c,n+1+1,prepend j (prepend 0 I)⟫

theorem Seen.record (seen : Seen P N s D b F₀) {Q : Condition V m s}
    (run : Realizes R N Q A D b F₀) (room : probesFit N)
    (law : RecordsBits A b c n F₀.col U q (zget F₀.names y))
    (path : Chain A.t A.h (cost A.h+1) F₀.col U)
    (hz : A.Number F₀.col 0 (zget F₀.names 0)) (hj : j < s) (hy : y < s)
    (fit : allowedCode N c n) (lo : Below s I) (al : Aligned D n I F₀.names q) :
    interp P 1 j y ↔
      ¬leq A.w (boundary (zget F₀.names y)) (π₁ (zget F₀.names j)) ∧ evaluate P c n I j := by
  have bound := (lo.cons (zero_le.trans_lt hj)).cons hj
  have form : fitsAt N c (n+1+1) := fit
  have sign := seen _ (form.legal bound)
  have aligned := (al.cons 0).cons j
  let z := ⟪zget F₀.names 0,zget F₀.names j⟫
  have pos : evaluate P c n I j ↔ bit b 11 c n F₀.col q z := by
    simpa [evaluate,slot,bit,appendPair,z] using
      sign.1.trans (on_tuple form bound aligned b F₀.col 0)
  have neg : ¬evaluate P c n I j ↔ bit b 12 c n F₀.col q z := by
    simpa [evaluate,slot,bit,appendPair,z] using
      sign.2.trans (on_tuple form bound aligned b F₀.col 1)
  constructor
  · intro hit
    have low := (seen.descent run room hz hj hy hit).resolve_left fun bad => by
      apply law.2.2.1
      rw [bad.1,← A.hb]
      exact (A.t.rep.le _ _).mpr (A.t.table.le_refl _)
    refine ⟨low,?_⟩
    by_contra miss
    exact (seen.delivery run room law path hz hj hy low).2 (neg.mp miss) hit
  exact fun h => (seen.delivery run room law path hz hj hy h.1).1 (pos.mp h.2)

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
