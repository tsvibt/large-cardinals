module

public import Cardinals.Triples.PowerPatterns

/-!
# Uniform formulas for agreement, matching and well-foundedness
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


local macro "profile_formula" : tactic =>
  `(tactic|  repeat' first | apply Written.conj | apply Written.disj | apply Written.negative | apply Written.both | apply Written.arrow | apply Written.univ | apply Written.someVar | apply Written.edge)
variable {α : Type*}

theorem Written.agree (r i j : α) :
    Written (fun (E : V → V → Prop) (ρ : α → V) => Profile.Agree E (ρ r) (ρ i) (ρ j)) := by
  unfold Profile.Agree
  profile_formula

theorem Written.good (i : α) :
    Written (fun (E : V → V → Prop) (ρ : α → V) => Profile.Good E (ρ i)) := by
  unfold Profile.Good
  profile_formula

theorem Written.region (i : α) :
    Written (fun (E : V → V → Prop) (ρ : α → V) => Profile.Region E (ρ i)) := by
  unfold Profile.Region
  profile_formula

theorem Written.stable (i j : α) :
    Written (fun (E : V → V → Prop) (ρ : α → V) => Profile.Stable E (ρ i) (ρ j)) := by
  unfold Profile.Stable Profile.Match
  profile_formula

theorem Written.related (i j : α) :
    Written (fun (E : V → V → Prop) (ρ : α → V) => Profile.Related E (ρ i) (ρ j)) := by
  unfold Profile.Related
  profile_formula

theorem Written.mem (i j : α) :
    Written (fun (E : V → V → Prop) (ρ : α → V) => Profile.Member E (ρ i) (ρ j)) := by
  unfold Profile.Member
  profile_formula

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
