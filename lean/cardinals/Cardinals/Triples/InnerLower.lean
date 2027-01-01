module

public import Cardinals.Triples.InnerApplication

/-!
# Uniform Σ₁ reflection for ZF from Full-Domain Triples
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

open FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection

/-- No standardness condition on the proof or the input. The nonstandard
bound is needed so the two structures have their full standard theories. -/
theorem zf_readback (f : V↓[ℒₒᵣ] ⊧ F) (big : Large k)
    (pr : Proof 𝗭𝗙 D (application assertion n)) : Holds syntaxTests.partialTrue n := by
  obtain ⟨N,bn,M,_,b,P,G,H,A,K,z,zf,R,sound⟩ := zf_sound f big D (application assertion n) n
  have innerZ : K.Sets↓[ℒₛₑₜ] ⊧* 𝗭 := Semantics.ModelsSet.of_subset zf Set.subset_union_left
  have bd : application assertion n+0 ≤ N := by rwa [add_zero]
  have hit := R.ambient_truth A le_rfl bd (sound D le_rfl _ pr)
  rw [A.input_eq le_rfl] at hit
  obtain ⟨L,_,wide⟩ := A.exists_along
  exact A.readback (A.traces_of_sections wide (A.sections wide) syntaxTests.partialTrue) n hit

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw

namespace Cardinals.Triples
open FFL.FirstOrder.SetTheory Reflection
open Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom

/-- PA proves the project's uniform arithmetic reflection sentence for ZF. -/
theorem f_implies_zf_reflection : 𝗣𝗔 ⊢ F 🡒 zfReflection := by
  apply Unbounded.complete
  intro B _ _ k big
  apply Semantics.Imp.models_imply.mpr
  intro f
  apply (Reflection.sentence_iff _ _).mpr
  rintro n ⟨_,_,p⟩
  obtain ⟨D,pr⟩ := (proofTest_iff 𝗭𝗙 n).mp p
  exact zf_readback f big pr

/-- The finite table principle implies Σ₁ soundness of ZF under the
fixed interpretation of arithmetic on ω. -/
theorem zf_reflection_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ArithmeticReflection 𝗭𝗙 :=
  zfReflection_iff.mp ((Semantics.Imp.models_imply.mp
    (models_of_provable (M := ℕ) inferInstance f_implies_zf_reflection)) (F_iff.mpr f))

end Cardinals.Triples
end
