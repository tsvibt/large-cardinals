module

public import Cardinals.Triples.NumEmbedding
public import Cardinals.Triples.AssignmentReadback

/-!
# Transferring bounded witnesses back to the source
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

variable {P : V → Prop} {M : V} {S : V → V → V → Prop}
open FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection
variable (A : ArithmeticModel N s a P S)
open Cardinals.Omega
open scoped Cardinals.Triples.Internal
variable [A.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭]

namespace ArithmeticModel
variable (large : Large N)
local notation "OmegaQ" => translation.Model A.system.world.Sets
include large

theorem image_ex (θ : V) : A.image (qqExs θ) = qqExs (A.image θ) :=
  Bounding.HierarchySymbol.DefinedFunction.sigmaZero_absolute_func (A.embedding large)
    qqExsists_defined qqExsists_defined ![θ]

theorem image_cons (x y : V) : A.image (x ∷ y) = A.image x ∷ A.image y :=
  Bounding.HierarchySymbol.DefinedFunction.sigmaZero_absolute_func (A.embedding large)
    adjoin_defined adjoin_defined ![x,y]

theorem absolute (e θ : V) :
    BoundedSatisfied (A.image e) (A.image θ) ↔ BoundedSatisfied e θ :=
  (Bounding.HierarchySymbol.Defined.shigmaOne_absolute (A.embedding large)
    BoundedSatisfied.defined BoundedSatisfied.defined ![e,θ]).symm

theorem witness_absolute (x y : V) :
    Selection.Witness (A.image x) (A.image y) ↔ Selection.Witness x y := by
  unfold Selection.Witness
  rw [← A.image_zero,← A.image_cons large]
  constructor
  · rintro ⟨θ,h,e,t⟩
    obtain ⟨u,rfl⟩ := A.initial h
    rw [← A.image_ex large] at e
    exact ⟨u,(A.image_le _ _).mp h,A.image_injective e,(A.absolute large _ _).mp t⟩
  rintro ⟨θ,h,e,t⟩
  exact ⟨A.image θ,(A.image_le _ _).mpr h,by rw [e,A.image_ex large],(A.absolute large _ _).mpr t⟩

/-- Exact criterion for a witness in the initial segment. No cofinality
or standardness assumption on either model is needed. -/
theorem bounded_readback (x : V) : Holds syntaxTests.partialTrue x ↔
    ∃ b : V, ∃ y ≤ A.image b, Selection.Witness (A.image x) y := by
  rw [Selection.witness_iff]
  constructor
  · rintro ⟨y,h⟩
    exact ⟨y,A.image y,le_rfl,(A.witness_absolute large _ _).mpr h⟩
  rintro ⟨b,y,h,t⟩
  obtain ⟨u,rfl⟩ := A.initial h
  exact ⟨u,(A.witness_absolute large _ _).mp t⟩

theorem escape (small : n ≤ s) {y : OmegaQ} (bad : ¬ Holds syntaxTests.partialTrue n)
    (wit : Selection.Witness (A.input n small) y) (m : V) : A.image m < y := by
  rw [A.input_eq small] at wit
  by_contra no
  exact bad ((A.bounded_readback large n).mpr ⟨m,y,le_of_not_gt no,wit⟩)

end ArithmeticModel

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
