module

public import Cardinals.Triples.SepEvaluation

/-!
# Soundness for arbitrary internal Zermelo proofs through a given bound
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

open Cardinals.Triples.Reflection FFL.FirstOrder.SetTheory

theorem Model.proof (A : Model N E S) (r : Room D N)
    (sep : ∀ p < D, p ∈ (𝗦𝗘𝗣).axiomClass → ∀ I, S p 0 I)
    (hd : d ≤ D) (pr : Proof 𝗭 d p) : ∀ I, Admits E I → S p 0 I := by
  apply (A.evaluation r).proof_sound 𝗭 _ hd pr
  intro q hq _ ax I _
  rcases (Theory.mem_axiomClass_union (T := 𝗕𝗦𝗧) (U := 𝗦𝗘𝗣)).mp ax with b | sp
  · obtain ⟨σ,mem,rfl⟩ := (Reflection.finite_iff _ basic_finite _).mp b
    exact (A.truth.sentence A.world σ (hq.le.trans r.1) I).mpr (models_theory_iff.mp A.basic σ mem)
  exact sep q hq sp I

/-- The same interpretation validates every proof through D. The extra
lower bound L can be set independently of the internal proof code. -/
theorem sound_in_model (model : V↓[ℒₒᵣ] ⊧ F) (D L : V) :
    ∃ N ≥ L, ∃ E : V → V → Prop, ∃ S : V → V → V → Prop,
      Model N E S ∧ ∀ d ≤ D, ∀ p, Proof 𝗭 d p → ∀ I, Admits E I → S p 0 I := by
  obtain ⟨k,h⟩ := shift_budget D
  obtain ⟨N,hN,E,S,A,valid⟩ := axioms_in_model model (D+L+k)
  have le : D+L+k ≤ N := (lt_add_one _).le.trans hN
  have r := h N ((add_le_add le_add_self le_rfl).trans hN)
  have dk : D ≤ D+L+k := le_self_add.trans le_self_add
  refine ⟨N,le_add_self.trans (le_self_add.trans le),E,S,A,fun d hd p pr => ?_⟩
  exact A.proof r (fun q hq => valid q (hq.le.trans dk)) hd pr

theorem no_false_proof (model : V↓[ℒₒᵣ] ⊧ F) :
    ¬Provable 𝗭 (⌜(⊥ : SetTheorySentence)⌝ : V) := by
  rintro ⟨d,pr⟩
  obtain ⟨N,b,E,S,A,h⟩ := sound_in_model model d (qqFalsum+0)
  exact A.truth.bot 0 0 b (h d le_rfl _ pr 0 A.admits_zero)

/-- F implies consistency of Zermelo set theory in PA, for the project's
actual Σ₁ presentation and provability predicate. -/
theorem f_implies_con_z : 𝗣𝗔 ⊢ F 🡒 ∼provabilityPred 𝗭 ⊥ := by
  apply Arithmetic.complete.{0}
  intro M _ _
  apply Semantics.Imp.models_imply.mpr
  intro model
  simpa [models_iff] using no_false_proof model

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
