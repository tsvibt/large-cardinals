module

public import Cardinals.Triples.NumTransfer
public import Cardinals.Triples.BoundedReadback

/-!
# Reading back a fixed sigma-one predicate, including witnesses above the source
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
local notation "OmegaQ" => translation.Model A.system.world.Sets
open Filter
open scoped Filter
variable {L : Filter (Page V)}

/-- The filter may depend on the model. It only needs to contain
arbitrarily wide samples and handle one fixed matrix. -/
def Traces (φ : Reflection.Predicate) :=
  ∃ L : Filter (Page V), L.NeBot ∧ Along P s L ∧ A.GraphTraces L ∧
    A.Prepared L (Verification.matrix φ).val

theorem readback {φ : Reflection.Predicate} (traces : A.Traces φ) (n : V)
    (yes : Holds φ (A.image n)) : Holds φ n := by
  obtain ⟨L,_,wide,g,ready⟩ := traces
  obtain ⟨y,t⟩ := (Verification.holds_iff _ _).mp yes
  have k := A.project_formula wide g (Verification.matrix φ).bounded ready ![y,A.image n]
  obtain ⟨G,eq,e⟩ := ((A.project_image wide n).and k).exists
  have v : A.project G ∘ ![y,A.image n] = ![A.project G y,n] := by
    funext i
    have hi : i = 0 ∨ i = 1 := by revert i; decide
    rcases hi with rfl | rfl
    · rfl
    exact eq
  rw [v] at e
  exact (Verification.holds_iff _ _).mpr ⟨A.project G y,(Verification.accepts_iff _ _ _).mpr
    (e.mpr ((Verification.accepts_iff _ _ _).mp t))⟩

theorem transfer (traces : A.Traces syntaxTests.partialTrue) (small : n ≤ s)
    (hit : A.system.world.Sets ⊧/![A.value n small] assertion) :
    Holds syntaxTests.partialTrue n := by
  obtain ⟨y,w,_⟩ := A.named_witness small hit
  rw [A.input_eq small] at w
  exact A.readback traces n ((Selection.witness_iff _).mpr ⟨y,w⟩)

end ArithmeticModel

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
