module

public import Cardinals.Triples.CapProgram

/-!
# Selecting the first literal without changing numerical readings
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


/-- The successor-only construction reads the first literal as a numeric
test on the whole domain. For a relation with forward data edges, the
reverse predecessor test distinguishes successor from the cutoff guard. -/
def Forward (R : V → V → Prop) := ∃ x y, x < y ∧ R x y

open Classical in
def firstSigns := if Forward A.rel then Window.signs A else A.signs

theorem first_safe : Safe (twoQualified A.E A.high) (firstSigns A) (0+1) := by
  unfold firstSigns
  split
  · exact Window.safe A
  exact Cell.arithmetic_safe A.t 5 A.B A.H A.hb (plain V) A.h A.rel A.ar A.high A.two_lt

theorem first_increases : (firstSigns A).Increasing (pairs (rel A)) := by
  unfold firstSigns
  split
  · exact Window.increases A
  exact first A

theorem first_numbers (hu : A.Number T i u) (hv : A.Number T j v) :
    (firstSigns A).pos.holds T ⟪u,v⟫ ↔ A.rel i j := by
  unfold firstSigns
  split
  · change Window.mixed A ⟪u,v⟫ ↔ _
    simp [Window.mixed,Window.inside,Trial.truth,Cell.arithmetic,hu.2.2.1,hv.2.2.1,hu.2.2.2,hv.2.2.2]
  change A.truth ⟪u,v⟫ ↔ _
  simp [Trial.truth,Cell.arithmetic,hu.2.2.1,hv.2.2.1,hu.2.2.2,hv.2.2.2]

def SelectionBank (N m b : V) :=
  Enough m N ∧ limit b = N ∧ Syntax.height b = A.h ∧ world (compile b) = A.w ∧ Room b ∧
    LiteralLaw (firstSigns A) A.other m b ∧
    ∀ c n, c+n ≤ N → IsSemiformula ℒₛₑₜ n c → Verified A.E A.high m b c n

end TrialOrder
end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
