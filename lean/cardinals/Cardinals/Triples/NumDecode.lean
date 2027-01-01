module

public import Cardinals.Triples.NumProbe

/-!
# Recovering both arithmetic graphs from sections of the test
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

variable (wide : Along P s L) (sections : A.Sections L)
include wide sections

theorem plus_codes (y : OmegaQ) : A.Coded fun x =>
    ∀ᶠ G in L, A.project G (x+y) = A.project G x + A.project G y := by
  obtain ⟨R,d,h⟩ := sections y
  refine A.coded_of_def (fun x => R (plus x 1) (plus (plus x y.val) 1))
    (by definability) ?_
  intro x
  have t := h (x+1) (x+y+1)
  simp only [Omega.Internal.val_add,Omega.Internal.val_one] at t
  refine t.trans (eventually_congr ?_)
  refine (((A.project_succ wide x).and (A.project_succ wide (x+y))).and
    (A.project_cmp wide (x+y) x)).mono ?_
  rintro G ⟨⟨e₁,e₂⟩,eq⟩
  rw [e₁,e₂]
  exact query_plus _ _ _ (le_of_not_gt fun lt => not_lt_of_ge le_self_add (eq.2.mp lt))

theorem times_codes (y : OmegaQ) : A.Coded fun x =>
    ∀ᶠ G in L, A.project G (x*y) = A.project G x * A.project G y := by
  obtain ⟨R,d,h⟩ := sections y
  refine A.coded_of_def (fun x => R (plus (plus (times x y.val) x) 1) x)
    (by definability) ?_
  intro x
  have t := h (x*y+x+1) x
  simp only [Omega.Internal.val_add,Omega.Internal.val_one,Omega.Internal.val_mul] at t
  refine t.trans (eventually_congr ?_)
  refine ((A.project_succ wide (x*y+x)).and
    (A.project_add_of_code wide (x*y) x (A.plus_codes wide sections x))).mono ?_
  rintro G ⟨e₁,e₂⟩
  rw [e₁,e₂]
  exact query_times _ _ _

theorem graphs_of_sections : A.GraphTraces L :=
  ⟨A.plus_codes wide sections,A.times_codes wide sections⟩

end ArithmeticModel

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
