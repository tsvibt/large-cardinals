module

public import Cardinals.Triples.NumTraces

/-!
# Taking arithmetic terms and atomic formulas to common pages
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

open FFL.FirstOrder.Semiterm Selection.Bounded
variable {n : ℕ}

variable (wide : Along P s L) (g : A.GraphTraces L)
include wide g

theorem project_term (σ : Fin n → OmegaQ) (t : ClosedSemiterm ℒₒᵣ n) :
    ∀ᶠ G in L, A.project G (valb σ t) = valb (A.project G ∘ σ) t := by
  induction t with
  | bvar j => exact Eventually.of_forall fun _ => rfl
  | fvar x => exact x.elim
  | func f v ih =>
    cases f with
    | zero => exact A.project_zero wide
    | one => exact A.project_one wide
    | add =>
      refine (((ih 0).and (ih 1)).and (A.project_add wide g (valb σ (v 0)) (valb σ (v 1)))).mono ?_
      rintro G ⟨⟨h,k⟩,e⟩
      exact e.trans (congrArg₂ (· + ·) h k)
    | mul =>
      refine (((ih 0).and (ih 1)).and (A.project_mul wide g (valb σ (v 0)) (valb σ (v 1)))).mono ?_
      rintro G ⟨⟨h,k⟩,e⟩
      exact e.trans (congrArg₂ (· * ·) h k)

theorem project_atomic (σ : Fin n → OmegaQ) (t r : ClosedSemiterm ℒₒᵣ n) :
    ∀ᶠ G in L, (valb (A.project G ∘ σ) t = valb (A.project G ∘ σ) r ↔ valb σ t = valb σ r) ∧
      (valb (A.project G ∘ σ) t < valb (A.project G ∘ σ) r ↔ valb σ t < valb σ r) := by
  refine (((A.project_term wide g σ t).and (A.project_term wide g σ r)).and
    (A.project_cmp wide (valb σ t) (valb σ r))).mono ?_
  rintro G ⟨⟨h,k⟩,e⟩
  rw [← h,← k]
  exact e

end ArithmeticModel

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
