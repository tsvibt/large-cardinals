module

public import Cardinals.Triples.RetainInitial

/-!
# Adding the new formula, current parameters and label at one index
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

variable {P E G : V}

theorem append_value (E m a : V) :
    ∃ G, (∀ i < m, zget G i = zget E i) ∧ zget G m = a := by
  obtain ⟨u,eq⟩ := constant_array a 1
  obtain ⟨G,keepOld,last⟩ := append_letters E m u 1
  have atM := (last 0 _root_.zero_lt_one).trans (eq 0 _root_.zero_lt_one)
  rw [add_zero] at atM
  exact ⟨G,keepOld,atM⟩

/-- P records the formula and the depth. Its third field is used only
for the initial request history and is not consulted by Ledger. -/
theorem append_kept (old : Ledger A D b P m T E) (fresh : Kept A D b c n T q a) :
    ∃ P' G, Ledger A D b P' (m+1) T G ∧
      (∀ i < m, zget P' i = zget P i ∧ zget G i = zget E i) ∧
      formulaOf P' m = c ∧ depthOf P' m = n ∧ tupleOf G m = q ∧ labelOf G m = a := by
  obtain ⟨P',same,code⟩ := append_value P m ⟪c,n,(0 : V)⟫
  obtain ⟨G,copy,value⟩ := append_value E m ⟪q,a⟫
  refine ⟨P',G,?_,fun i hi => ⟨same i hi,copy i hi⟩,?_⟩
  · intro i hi
    unfold formulaOf depthOf tupleOf labelOf
    rcases (lt_succ_iff_le.mp hi).lt_or_eq with lt | rfl
    · rw [same i lt,copy i lt]
      exact old i lt
    simp only [code,value,pi₁_pair,pi₂_pair]
    exact fresh
  simp [formulaOf,depthOf,tupleOf,labelOf,code,value]

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
