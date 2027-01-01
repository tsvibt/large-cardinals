module

public import Cardinals.Triples.SepInstance

/-!
# Internal universal closure at a fixed truth bound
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

namespace Profile.Matrix

variable {Dom : V → Prop}
variable {E : V → V → Prop} {S : V → V → V → Prop} {J : V}

open Cardinals.Triples.Reflection

theorem Truth.close_all (sat : Truth N E S Dom) (sf : IsSemiformula ℒₛₑₜ n c)
    (bd : qqAlls c n+0 ≤ N) (h : c+n ≤ N → ∀ I, S c n I) :
    ∀ I, S (qqAlls c n) 0 I := by
  let Q (j : V) := ∀ b : V, IsSemiformula ℒₛₑₜ j b → qqAlls b j+0 ≤ N →
    (b+j ≤ N → ∀ I, S b j I) → ∀ I, S (qqAlls b j) 0 I
  have d : ℒₒᵣ-predicate Q := by
    have := sat.defined
    have := sf_def (M := V) ℒₛₑₜ
    have : ℒₒᵣ-function₂[V] qqAlls := FFL.FirstOrder.Defined.to_definable ⟨qqAlls_defined.df⟩
    unfold Q
    definability
  refine Descent.induction d ?_ ?_ n c sf bd h
  · intro b _ bd yes
    simpa using yes (by simpa using bd)
  intro j ih b hb bd yes
  rw [qqAlls_succ'] at bd ⊢
  refine ih (qqAll b) (IsSemiformula.all.mpr hb) bd ?_
  intro bound I
  exact (sat.all _ _ _ bound hb).mpr fun x _ => yes (bindBudget bound (by simp)) _

/-- Universal closure in the presentation of the axiom class.
The reopened formula may have a different code, hence the second bound. -/
theorem Truth.close (sat : Truth N E S Dom) (h : IsClosure ℒₛₑₜ p q)
    (a : p+0 ≤ N) (d : q+0 ≤ N) (valid : ∀ I, S q 0 I) : ∀ I, S p 0 I := by
  obtain ⟨b,hb,rfl,rfl⟩ := h
  let j := bv ℒₛₑₜ b
  have w : IsSemitermVec ℒₛₑₜ j 0 (fvarVec j) := by
    refine IsSemitermVec.iff.mpr ⟨len_fvarVec j,?_⟩
    intro i hi
    rw [nth_fvarVec j i hi]
    simp
  apply sat.close_all hb.isSemiformula a
  intro bound I
  have inst : Inst j 0 (fvarVec j) I I := by
    intro i hi
    rw [nth_fvarVec j i hi,addrVal,free_position,add_zero]
  exact (sat.substitute inst (.inr hb) w hb.isSemiformula bound d).mp (valid I)

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
