module

public import Cardinals.Triples.SelectCollect
public import Cardinals.Triples.NumModel

/-!
# Witness bounds in the same arithmetic model used for proof soundness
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

variable {P : V → Prop} {G : V → V → V → Prop}

theorem ArithmeticModel.cutoffs (A : ArithmeticModel N s a P G) :
    Regions P s (s+1) (s+1+1) ∧ AgreesBelow N P (s+1) (s+1+1) := by
  obtain ⟨M,data,_,le⟩ := A.origin
  exact ⟨data.regions,fun c n I fit => data.agreement c n I ⟨fit.1.trans le,fit.2⟩⟩

theorem ArithmeticModel.witnesses (A : ArithmeticModel N s a P G)
    (bd : ∀ u ≤ k, commonCode u+(1+1) ≤ N) : BoundedWitnesses k P (s+1) := by
  obtain ⟨M,data,sat,le⟩ := A.origin
  exact data.agreement.bounded sat data.regions (fun u hu => (bd u hu).trans le)

/-- Both the requested graph budget and the numerical segment can
be nonstandard. All conclusions use one and the same predicate P. -/
theorem model_with_bounds (f : V↓[ℒₒᵣ] ⊧ F) (k s : V) :
    ∃ N ≥ k+1, ∃ a, ∃ P : V → Prop, ∃ G : V → V → V → Prop,
      ArithmeticModel N s a P G ∧ Regions P s (s+1) (s+1+1) ∧
      AgreesBelow N P (s+1) (s+1+1) ∧ BoundedWitnesses k P (s+1) := by
  obtain ⟨N,hN,bd⟩ := common_budget k
  obtain ⟨a,P,G,A⟩ := arithmetic_model f N s
  exact ⟨N,hN,a,P,G,A,A.cutoffs.1,A.cutoffs.2,A.witnesses bd⟩

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
