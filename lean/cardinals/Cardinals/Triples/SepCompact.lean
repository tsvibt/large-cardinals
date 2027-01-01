module

public import Cardinals.Triples.SepZermelo
public import Foundation.FirstOrder.Tarski.Ultraproduct

/-!
# External satisfiability of Zermelo set theory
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



open FFL.FirstOrder.SetTheory

/-- Compactness combines the standard finite fragments even for a
standard source. The resulting model need not be definable in the source. -/
theorem zermelo_satisfiable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (model : M↓[ℒₒᵣ] ⊧ F) : Satisfiable 𝗭 := by
  apply FFL.FirstOrder.compact.mpr
  intro u sub
  obtain ⟨E,W,h⟩ := zermelo_finite model u sub
  exact satisfiable_intro W.Sets h

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
