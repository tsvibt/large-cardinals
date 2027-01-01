module

public import Cardinals.Triples.ReplFilter

/-!
# Closing Replacement with parameters restricted to actual set names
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

variable {E : V → V → Prop} {S : V → V → V → Prop} {J : V}
variable {t : V}

open Cardinals.Triples.Reflection FFL.FirstOrder.SetTheory

variable {Dom : V → Prop}

theorem Truth.close_all_allowed (sat : Truth N E S Dom) (de : ℒₒᵣ-predicate Dom) (sf : IsSemiformula ℒₛₑₜ n c)
    (bd : qqAlls c n+0 ≤ N) (h : c+n ≤ N → ∀ I, Allowed Dom I → S c n I) :
    ∀ I, Allowed Dom I → S (qqAlls c n) 0 I := by
  let Q (j : V) := ∀ b : V, IsSemiformula ℒₛₑₜ j b → qqAlls b j+0 ≤ N →
    (b+j ≤ N → ∀ I, Allowed Dom I → S b j I) → ∀ I, Allowed Dom I → S (qqAlls b j) 0 I
  have d : ℒₒᵣ-predicate Q := by
    have := sat.defined
    have := allowed_def de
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
  intro bound I ok
  exact (sat.all _ _ _ bound hb).mpr fun x gx => yes (bindBudget bound (by simp)) _ (ok.push gx)

/-- Universal closure in the presentation of the axiom class.
The reopened formula may have a different code, hence the second bound. -/
theorem Truth.close_allowed (sat : Truth N E S Dom) (de : ℒₒᵣ-predicate Dom) (h : IsClosure ℒₛₑₜ p q)
    (a : p+0 ≤ N) (d : q+0 ≤ N) (valid : ∀ I, Allowed Dom I → S q 0 I) : ∀ I, Allowed Dom I → S p 0 I := by
  obtain ⟨b,hb,rfl,rfl⟩ := h
  let j := bv ℒₛₑₜ b
  have w : IsSemitermVec ℒₛₑₜ j 0 (fvarVec j) := by
    refine IsSemitermVec.iff.mpr ⟨len_fvarVec j,?_⟩
    intro i hi
    rw [nth_fvarVec j i hi]
    simp
  apply sat.close_all_allowed de hb.isSemiformula a
  intro bound I ok
  have inst : Inst j 0 (fvarVec j) I I := by
    intro i hi
    rw [nth_fvarVec j i hi,addrVal,free_position,add_zero]
  exact (sat.substitute inst (.inr hb) w hb.isSemiformula bound d).mp (valid I ok)

theorem Truth.close_good (sat : Truth N E S) (de : ℒₒᵣ-relation E) (h : IsClosure ℒₛₑₜ p q)
    (a : p+0 ≤ N) (d : q+0 ≤ N) (valid : ∀ I, Admits E I → S q 0 I) : ∀ I, Admits E I → S p 0 I :=
  sat.close_allowed (good_def de) h a d valid

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
