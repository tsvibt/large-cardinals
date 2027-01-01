module

public import Cardinals.Triples.CapMarker

/-!
# Moving a cutoff while retaining qualification at a common column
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

theorem markers (lo : Labels (carrier A.w))
    (large : A.t.table.lt (point A.t A.B A.H) lo)
    (low : A.t.table.lt lo (point A.t S 0))
    (first : Edge A.t A.h S O) (mid : Edge A.t A.h O D)
    (start : Edge A.t A.h O T) (other : Edge A.t A.h D T)
    (f : Action A.t (point A.t A.B A.H)) (move : f.Sends A.h S O) (next : f.Sends A.h O D) :
    ∃ p, A.L.valid (point A.t O 0) p ∧
      Marks A T S (A.L.extend (point A.t O 0) (point A.t T 0) p) ∧
      Marks A T O (A.L.push f (point A.t O 0) (point A.t T 0) p) := by
  let z := A.seed lo S
  have ok : Active A.t (coord A.t O 0) z := (A.seed_ok lo large low first).1
  have ties := seed_ties A lo large low first
  have hp := (A.admit ok).1
  refine ⟨_,hp,mark_extension A ok ties first start,?_⟩
  let v := A.plan.dom.push f (point A.t O 0) (point A.t D 0) z
  have le := (next 0 zero_le).1
  have live := other.source.start
  have okD : Active A.t (coord A.t D 0) v :=
    A.plan.dom.push_valid f (x := point A.t O 0) (a := z) ok le live
  have hm := A.plan.head.move (x := point A.t O 0) (y := point A.t D 0)
    (a := z) ok f le live
  have newTie (i : V) (hi : i ≤ 5) :
      A.t.table.tie (point A.t O i) (point A.t (π₂ v) i) := by
    have hi' := hi.trans ((lt_add_one _).le.trans A.high)
    exact A.t.table.tie_trans (A.t.table.tie_symm (move i hi'))
      (A.t.table.tie_trans (f.map.tie (ties i hi)) (hm i hi))
  have h := mark_extension A okD newTie mid other
  have shift := A.plan.push_index A.ready (X := point A.t O 0) (Y := point A.t D 0)
    (p := z) ok f le live
  rw [← A.L.extend_push f hp le live
    (A.t.table.le_of_lt (other.sep zero_le zero_le)) other.target.start]
  erw [shift]
  exact h

end Window
end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
