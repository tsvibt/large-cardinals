module

public import Cardinals.Triples.RetainBind

/-!
# Fill the next parameters using the common numerical and record names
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

variable {P E nums outs s : V}

theorem next_tuple (joint : Joint A s m D b T x d P E nums outs)
    (refs : V) (valid : ∀ i < width D n, validRef s m (zget refs i)) :
    ∃ q, readyAt A D (pastAt A.h x m) n q ∧
      ∀ i < width D n, item q i = nameFrom nums outs (zget refs i) := by
  let read (i a : V) :=
    (π₁ (zget refs i) = 0 → a = zget nums (π₂ (zget refs i))) ∧
    (π₁ (zget refs i) ≠ 0 → a = zget outs (π₂ (zget refs i)))
  have ar : ℒₒᵣ-relation read := by unfold read; definability
  have ex (i : V) (_ : i < width D n) : ∃ a, read i a := by
    by_cases h : π₁ (zget refs i) = 0
    · exact ⟨zget nums (π₂ (zget refs i)),fun _ => rfl,fun ne => (ne h).elim⟩
    exact ⟨zget outs (π₂ (zget refs i)),fun eq => (h eq).elim,fun _ => rfl⟩
  obtain ⟨G,get⟩ := array_choice ar ex
  obtain ⟨q,last,each⟩ := from_array G (width D n) 0
  have same (i) (hi : i < width D n) :
      item q i = nameFrom nums outs (zget refs i) ∧ usable A (pastAt A.h x m) (item q i) := by
    rw [each i hi,add_zero]
    unfold nameFrom
    rcases valid i hi with ⟨eq,hk⟩ | ⟨ne,hk⟩
    · rw [(get i hi).1 eq,ite_eq_left eq]
      have num := joint.numbers _ hk
      exact ⟨rfl,num.1,num.2.1⟩
    rw [(get i hi).2 ne,ite_eq_right ne]
    exact ⟨rfl,joint.labels _ hk⟩
  exact ⟨q,⟨⟨last,fun i hi => (same i hi).2.1⟩,fun i hi => (same i hi).2.2⟩,
    fun i hi => (same i hi).1⟩

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
