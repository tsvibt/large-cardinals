module

public import Cardinals.Triples.SelectSchemes

/-!
# One smaller structure with uniformly bounded represented schemes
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
open FFL.FirstOrder.SetTheory

/-- k bounds raw representations, with no standardness restriction.
InnerRepresent and InnerSchemes apply this to translated matrices.
InnerProof handles internal ZF proofs using the resulting interpretation. -/
theorem model_with_schemes (f : V↓[ℒₒᵣ] ⊧ F) (k s : V) :
    ∃ N ≥ k+1, ∃ b, ∃ P : V → Prop, ∃ G : V → V → V → Prop,
      ArithmeticModel N s b P G ∧ AgreesBelow N P (s+1) (s+1+1) ∧
      Separation k P ∧ StrongCollection k P (s+1) ∧
      ∃ K : Interior P s (s+1) (s+1+1) b,
        K.Sets↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧 ∧ K.Separates k ∧ K.Collects k ∧ K.Replaces k := by
  obtain ⟨L,budget⟩ := marker_budget k
  obtain ⟨B,_,_,bound⟩ := separation_budget k
  let H := k+L+B+(rangeCode+(1+1))
  obtain ⟨N,hN,b,P,G,A,agree,_,_,K,bst⟩ := model_with_interior f H s
  obtain ⟨M,data,sat,le⟩ := A.origin
  have large := (lt_add_one H).le.trans (hN.trans le)
  have lm : L ≤ M := le_add_self.trans (le_self_add.trans (le_self_add.trans large))
  have bm : B ≤ M := le_add_self.trans (le_self_add.trans large)
  obtain ⟨top,D,size,real⟩ := data.selected
  have ranges := real.range_rows sat size Wire.has_forward data.room top (le_add_self.trans large)
  have strong := data.strong_collection sat ranges K.copies (budget M lm)
  have root : Rooted (cutCondition s) := fun _ _ _ _ h => h.1 0 zero_le
  have sep : Separation k P := fun u hu sf =>
    real.separates (cutTest Wire.rel Wire.rel_def M D s) root size data.room sat sf ((bound u hu).trans bm)
  have small : k ≤ H := le_self_add.trans (le_self_add.trans le_self_add)
  exact ⟨N,(add_le_add small le_rfl).trans hN,b,P,G,A,agree,sep,strong,K,bst,
    K.separate sep,K.collect strong,K.replacement (K.collect strong)⟩

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
