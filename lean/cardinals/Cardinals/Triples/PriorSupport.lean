module

public import Cardinals.Triples.PriorInstall
public import Cardinals.Triples.TupleFill

/-!
# Nonempty assignment spaces even at nonstandard widths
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

theorem repeat_param (hu : A.Number U k u) (D n : V) :
    ∃ q, (par A D n).valid (point A.t U 0) q ∧ (qual A D n).holds U q ∧
      ∀ j < width D n, item q j = u := by
  obtain ⟨arr,all⟩ := constant_array u (width D n)
  obtain ⟨q,last,each⟩ := from_array arr (width D n) 0
  have eq (j : V) (lt : j < width D n) : item q j = u := by
    rw [each j lt,add_zero,all j lt]
  refine ⟨q,⟨last,?_⟩,?_,eq⟩
  · intro j lt
    rw [eq j lt]
    exact hu.1
  intro j lt
  rw [eq j lt]
  exact hu.2.1

theorem numerical (recT : RecordsBits A b c n T W q a) (hu : A.Number T k u)
    (hv : A.Number T m v) :
    Job.Agrees (bit b 11 c n T q ⟪u,v⟫) (bit b 12 c n T q ⟪u,v⟫)
      (A.rows.pos.holds W (later A T W a ⟪u,v⟫)) (A.rows.neg.holds W (later A T W a ⟪u,v⟫)) := by
  have hz : A.K.valid (point A.t T 0) ⟪u,v⟫ :=
    (A.L.prod_valid A.L _ _ _).mpr ⟨hu.1,hv.1⟩
  have l : A.E.holds T (π₁ ⟪u,v⟫) := by rw [pi₁_pair]; exact hu.2.1
  have rgt : A.E.holds T (π₂ ⟪u,v⟫) := by rw [pi₂_pair]; exact hv.2.1
  have lo : ¬Outside A.w a ⟪u,v⟫ := by
    rw [Outside,pi₁_pair,pi₂_pair,hu.2.2.1,hv.2.2.1]
    exact fun bad => bad.elim recT.2.2.2.1 recT.2.2.2.1
  exact (recT.2.2.2.2.2.2 _ hz l rgt lo).2.2

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
