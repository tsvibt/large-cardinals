module

public import Cardinals.Triples.WireSection
public import Cardinals.Triples.Standard

/-!
# Full-Domain Triples implies uniform arithmetic reflection for Zermelo set theory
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

theorem supply_sections (f : V↓[ℒₒᵣ] ⊧ F) (big : Large k) (m : V) : SectionSupply m := by
  obtain ⟨N,hN,s,hs,a,P,S,A,ax,L,ne,wide⟩ := supply_base f big m
  exact ⟨N,hN,s,hs,a,P,S,A,ax,L,ne,wide,A.sections wide⟩

end Profile.Bottom
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw

namespace Cardinals.Triples
open FFL.FirstOrder.SetTheory Reflection
open Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom

/-- PA proves the uniform reflection sentence for the existing presentation
of Z from the original full-domain triple sentence. -/
theorem f_implies_z_reflection : 𝗣𝗔 ⊢ F 🡒 zReflection :=
  lower_of_sections (fun _ _ _ _ big f => supply_sections f big)

/-- The external corollary stated only in terms of finite tables and
ordinary Σ₁ soundness under the omega interpretation. -/
theorem z_reflection_of_triples
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ArithmeticReflection 𝗭 :=
  zReflection_iff.mp ((Semantics.Imp.models_imply.mp
    (models_of_provable (M := ℕ) inferInstance f_implies_z_reflection)) (F_iff.mpr f))

end Cardinals.Triples
end
