module

public import Cardinals.Triples.PriorGate

/-!
# Guard the pulled compiler output and bound the cost before selecting a formula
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

abbrev cost (h : V) := unary (0+1+h)

theorem guarded_safe {Y : Signs (domain A.L (width D (n+1+1))) r}
    (start : Column A.t A.H A.B)
    (old : Safe ((qual A D (n+1+1)).raise A.high) Y A.h)
    (ri : r ≤ i) (six : 5+1 ≤ i) (high : i+1+1 < A.h) :
    Safe (ctx A D n) ((((appendSlots A.L D n).signs Y).raise ri).guarded
      ((gate A D n).raise six)) (cost A.h) := by
  have hi := (lt_add_one i).trans ((lt_add_one _).trans high)
  apply Safe.guarded start high
  apply Safe.pad _ start ri hi
  apply Projection.safe _ old
  intro S a _ good
  change ∀ j < width D (n+1+1), A.E.holds S (item (appendPair a) j)
  exact append_all (A.E.holds S) good.1.1 ⟨good.1.2.1,good.2.1⟩ ⟨good.1.2.2,good.2.2⟩

def task {D n r i : V} (Y : Signs (domain A.L (width D (n+1+1))) r)
    (ri : r ≤ i) (six : 5+1 ≤ i) (high : i+1+1 < A.h) : Job V where
  D := A
  F := par A D n
  r := i+1+1
  ir := add_le_add_left (show 1 ≤ i+1 by rw [add_comm]; exact le_self_add) 1
  rh := high
  Y := (((appendSlots A.L D n).signs Y).raise ri).guarded ((gate A D n).raise six)

def program {Y : Signs (domain A.L (width D (n+1+1))) r}
    (start : Column A.t A.H A.B)
    (old : Safe ((qual A D (n+1+1)).raise A.high) Y A.h)
    (inc : Y.Increasing (listOrder (rel A) (width D (n+1+1))))
    (ri : r ≤ i) (six : 5+1 ≤ i) (high : i+1+1 < A.h) :
    (task A Y ri six high).Program (cost A.h) where
  start := start
  params := (qual A D n).raise (six.trans ((lt_add_one i).le.trans (lt_add_one _).le))
  C := ctx A D n
  safe := guarded_safe A start old ri six high
  context := by
    intro X q z _ _ saved _ pair
    change (qual A D n).holds X (π₁ ⟪q,z⟫) ∧ (low A).holds X (π₂ ⟪q,z⟫)
    rw [pi₁_pair,pi₂_pair]
    exact ⟨saved,pair⟩
  inc := ((append_inc (self A) inc).raise ri).guarded ((gates A D n).1.raise six)
    ((gates A D n).2.raise six)

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
