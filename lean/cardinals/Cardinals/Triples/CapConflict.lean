module

public import Cardinals.Triples.CapTuple

/-!
# A one-edge comparison cost for an entire old assignment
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

namespace Window
variable {s C J I P Q E G R L O : V}

variable {j₀ : Action A.t (point A.t A.B A.H)}

theorem conflict (L : Layout A S O U T W l p j₀)
    (old : Small A T (A.L.extend (point A.t O 0) (point A.t T 0) p) D n u)
    {Y : Signs (par A D (n+1)) r}
    (ri : r ≤ i) (sr : 5+1 ≤ i) (rh : i < A.h) (cost : m+1 ≤ l)
    (inc : Y.Increasing (listOrder (rel A) (width D (n+1))))
    (safe : Safe ((qual A D (n+1)).raise A.high) Y m)
    (yes : Y.pos.holds T ⟪u,A.L.extend (point A.t O 0) (point A.t T 0) p⟫)
    (opp : Y.neg.holds T ⟪u,A.L.push j₀ (point A.t O 0) (point A.t T 0) p⟫) : False := by
  obtain ⟨_,path,_⟩ := L.tail.split_at cost
  have av := L.av.next L.first
  refine cut_clash (params := A.E.raise sr) (good := (qual A D n).raise sr)
    rh L.base av L.start L.other j₀ (L.sends.mono rh.le)
    L.av.start (A.t.table.le_of_lt (L.first.sep zero_le zero_le)) L.fixed L.valid
    old.1 (tuple_roll A L old) (pull_inc A (inc.1.raise ri)) (pull_inc A (inc.2.raise ri)) ?_
    L.large.1.2 old.2.1 ((pull_iff A).mpr yes) ((pull_iff A).mpr opp) path
  intro X Z d z here tail hd ed hz ez pos neg
  exact safe.direct here tail (append_valid A hz hd) (append_qual A ez ed)
    ⟨(pull_iff A).mp pos,(pull_iff A).mp neg⟩

end Window
end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
