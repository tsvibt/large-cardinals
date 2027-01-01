module

public import Cardinals.Triples.NumSystem

/-!
# Induction on the well-founded numerical row by a minimal counterexample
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

variable {P : V → Prop} {M : V}

namespace System

variable (A : System P a)
include A

theorem cases_on (hx : interp P 1 x a) :
    Twins (interp P 1) x 0 ∨ ∃ y, interp P 1 y a ∧ Hop P x y := by
  by_cases h : ∃ i, interp P 1 i x
  · obtain ⟨i,hi⟩ := h
    obtain ⟨y,step⟩ := A.previous ((A.row x).mp hx).1 hi
    exact .inr ⟨y,(A.row y).mpr ⟨⟨x,step⟩,A.world.down
      ((A.row x).mp hx).2 (A.step step).1⟩,step⟩
  exact .inl fun j => iff_of_false (fun hj => h ⟨j,hj⟩) (A.empty j)

/-- The counterexamples need only have a literal cut on the numerical row. -/
theorem induct {Q : V → Prop}
    (cut : ∃ b, ∀ i, interp P 1 i b ↔ interp P 1 i a ∧ ¬Q i)
    (base : ∀ x, interp P 1 x a → Twins (interp P 1) x 0 → Q x)
    (step : ∀ x y, interp P 1 x a → interp P 1 y a → Hop P y x → Q x → Q y)
    (hx : interp P 1 x a) : Q x := by
  obtain ⟨b,hb⟩ := cut
  by_contra bad
  obtain ⟨y,hy,minimal⟩ := ((A.row x).mp hx).2 b ((hb x).mpr ⟨hx,bad⟩)
  obtain ⟨ya,no⟩ := (hb y).mp hy
  apply no
  rcases A.cases_on ya with empty | ⟨z,za,yz⟩
  · exact base y ya empty
  apply step z y za ya yz
  exact Classical.byContradiction fun fail =>
    minimal z (A.step yz).1 ((hb z).mpr ⟨za,fail⟩)

/-- Any row containing zero and closed under the selected successor
contains every good numerical name up to equivalence. -/
theorem least (zero : Member (interp P 1) 0 b)
    (step : ∀ x y, interp P 1 x a → interp P 1 y a → Hop P y x →
      Member (interp P 1) x b → Member (interp P 1) y b)
    (hx : interp P 1 x a) : Member (interp P 1) x b :=
  A.induct (Q := fun i => Member (interp P 1) i b) (A.omitMem b a) (fun _ _ h =>
    A.world.transport (A.world.twins h).symm (A.world.refl b) zero) step hx

end System

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
