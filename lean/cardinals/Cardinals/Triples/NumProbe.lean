module

public import Cardinals.Triples.NumLower

/-!
# One arithmetic test with a numerical parameter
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

/-- A binary relation for each fixed parameter. The specification uses
only source arithmetic on page values. -/
def Sections (L : Filter (Page V)) :=
  ∀ y : OmegaQ, ∃ R : A.system.world.Sets → A.system.world.Sets → Prop, (ℒₛₑₜ-relation R) ∧
    ∀ u v : OmegaQ, R u.val v.val ↔
      ∀ᶠ G in L, query (A.project G y) (A.project G u) (A.project G v)

theorem coded_of_def {Q : OmegaQ → Prop} (R : A.system.world.Sets → Prop)
    (d : ℒₛₑₜ-predicate R) (e : ∀ x : OmegaQ, R x.val ↔ Q x) : A.Coded Q := by
  refine ⟨SetTheory.sep ω R d,fun x => ?_⟩
  rw [mem_sep_iff,and_iff_right ((dom_iff _).mp x.dom),e]

end ArithmeticModel

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
