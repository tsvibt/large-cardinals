module

public import Cardinals.Triples.InnerModel
public import Cardinals.Triples.SepCompact

/-!
# ZF consistency and finite fragments over arbitrary source models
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

namespace Profile.Bottom

open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection

/-- Proof soundness without a nonstandardness hypothesis. This version
only asks for a bounded fragment of the standard theory. -/
theorem bounded_zf (f : V↓[ℒₒᵣ] ⊧ F) (D L : V) :
    ∃ N ≥ L, ∃ b, ∃ P : V → Prop, ∃ H : V → V → V → Prop,
      ∃ K : Interior P 0 (0+1) (0+1+1) b,
        K.Interpretation N H ∧
        (∀ φ ∈ 𝗭𝗙, (⌜φ⌝ : V) ≤ L → K.Sets↓[ℒₛₑₜ] ⊧ φ) ∧
        ∀ l ≤ D, ∀ p, Proof 𝗭𝗙 l p → H p 0 0 := by
  obtain ⟨v,shift⟩ := shift_budget D
  obtain ⟨N,hn,valid⟩ := Interior.axiom_budget (D+L+v)
  obtain ⟨_,_,b,P,_,H,_,K,R⟩ := paired_model f N 0
  have qn := (lt_add_one _).le.trans hn
  have lq : L ≤ D+L+v := le_add_self.trans le_self_add
  have dq : D ≤ D+L+v := le_self_add.trans le_self_add
  have room := shift N ((add_le_add le_add_self le_rfl).trans hn)
  have ax := valid R
  refine ⟨N,lq.trans qn,b,P,H,K,R,?_,fun _ h _ pr => R.proof room ax dq h pr 0 K.zero_allowed⟩
  intro φ h bd
  exact (R.sentence φ (bd.trans (lq.trans qn)) 0).mp
    (ax _ (bd.trans lq) (Theory.quote_mem_axiomClass h) 0 K.zero_allowed)

theorem no_zf_contradiction (f : V↓[ℒₒᵣ] ⊧ F) :
    ¬Provable 𝗭𝗙 (⌜(⊥ : SetTheorySentence)⌝ : V) := by
  rintro ⟨d,pr⟩
  obtain ⟨_,b,_,_,_,_,R,_,h⟩ := bounded_zf f d (qqFalsum+0)
  exact R.truth.bot 0 0 b (h d le_rfl _ pr)

theorem zf_satisfiable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (f : M↓[ℒₒᵣ] ⊧ F) : Satisfiable 𝗭𝗙 := by
  classical
  apply FFL.FirstOrder.compact.mpr
  intro u sub
  have bound (t : Finset SetTheorySentence) : ∃ k : M, ∀ φ ∈ t, (⌜φ⌝ : M) ≤ k := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert a t _ ih =>
      obtain ⟨k,h⟩ := ih
      refine ⟨k+⌜a⌝,fun φ hφ => ?_⟩
      rcases Finset.mem_insert.mp hφ with rfl | mem
      · exact le_add_self
      exact (h φ mem).trans le_self_add
  obtain ⟨k,hk⟩ := bound u
  obtain ⟨_,_,_,_,_,K,_,valid,_⟩ := bounded_zf f 0 k
  exact satisfiable_intro K.Sets (models_theory_iff.mpr fun φ h => valid φ (sub h) (hk φ h))

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw

namespace Cardinals.Triples
open FFL.FirstOrder.SetTheory Reflection FFL.FirstOrder.Arithmetic.Bootstrapping
open Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom

theorem f_implies_con_zf : 𝗣𝗔 ⊢ F 🡒 ∼provabilityPred 𝗭𝗙 ⊥ := by
  apply Arithmetic.complete.{0}
  intro M _ _
  apply Semantics.Imp.models_imply.mpr
  intro model
  simpa [models_iff] using no_zf_contradiction model

end Cardinals.Triples
end
