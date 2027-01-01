module

public import Cardinals.Triples.SepStandard

/-!
# Full standard Separation at a nonstandard bound, and finite fragments in every source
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

open FFL.FirstOrder.SetTheory

/-- Every internally bounded group of standard Zermelo axioms holds on
the same quotient with ordinary first-order semantics. -/
theorem zermelo_below (model : V↓[ℒₒᵣ] ⊧ F) (k : V) :
    ∃ N ≥ k+1, ∃ E : V → V → Prop, ∃ S : V → V → V → Prop,
      ∃ A : Model N E S, ∀ φ ∈ 𝗭, (⌜φ⌝ : V) ≤ k → A.world.Sets↓[ℒₛₑₜ] ⊧ φ := by
  obtain ⟨N,nk,E,S,A,valid⟩ := axioms_in_model model k
  refine ⟨N,nk,E,S,A,?_⟩
  rintro φ (basic | sep) h
  · exact models_theory_iff.mp A.basic φ basic
  have b := h.trans ((lt_add_one _).le.trans nk)
  exact (A.truth.sentence A.world φ b 0).mp (valid _ h (Theory.quote_mem_axiomClass sep) 0)

/-- A single world satisfies full standard Z when the source has an
element above all standard naturals. No compactness in this theorem. -/
theorem zermelo_in_nonstandard (model : V↓[ℒₒᵣ] ⊧ F) (k : V) (big : ∀ n : ℕ, (n : V) ≤ k) :
    ∃ N ≥ k+1, ∃ E : V → V → Prop, ∃ S : V → V → V → Prop,
      ∃ A : Model N E S, A.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭 := by
  obtain ⟨N,nk,E,S,A,h⟩ := zermelo_below model k
  refine ⟨N,nk,E,S,A,models_theory_iff.mpr fun φ hφ => h φ hφ ?_⟩
  rw [Sentence.quote_eq_encode]
  exact big _

theorem zermelo_finite (model : V↓[ℒₒᵣ] ⊧ F) (u : Finset SetTheorySentence) (sub : ↑u ⊆ 𝗭) :
    ∃ E : V → V → Prop, ∃ W : Profile.World E, W.Sets↓[ℒₛₑₜ] ⊧* (u : SetTheory) := by
  classical
  have bound (s : Finset SetTheorySentence) : ∃ k : V, ∀ φ ∈ s, (⌜φ⌝ : V) ≤ k := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert a s _ ih =>
      obtain ⟨k,h⟩ := ih
      refine ⟨k+⌜a⌝,fun φ hφ => ?_⟩
      rcases Finset.mem_insert.mp hφ with rfl | mem
      · exact le_add_self
      exact (h φ mem).trans le_self_add
  obtain ⟨k,hk⟩ := bound u
  obtain ⟨_,_,E,_,A,h⟩ := zermelo_below model k
  exact ⟨E,A.world,models_theory_iff.mpr fun φ hφ => h φ (sub hφ) (hk φ hφ)⟩

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
