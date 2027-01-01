module

public import Cardinals.Triples.PowerFormulas

/-!
# A fixed list of unary separation instances for the quotient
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


namespace Profile

variable {α : Type*}

def Twins (E : α → α → Prop) (x y : α) := ∀ i, E i x ↔ E i y
def Twice (E : α → α → Prop) (x y : α) := ∃ z, Related E x z ∧ Related E z y

/-- No codes for ordered pairs are needed. The three invariance tests
give reflexivity, composition, and the converse of member matching. -/
def Basis (E : α → α → Prop) :=
  (∀ r i, Cuts E (Diamond E r i)) ∧
  (∀ b, Cuts E (Invariant E (Twins E) b)) ∧
  (∀ b, Cuts E (Invariant E (Twice E) b)) ∧
  (∀ b, Cuts E (Invariant E (Match E (Related E)) b)) ∧
  (∀ t x, Cuts E (fun j => E j t ∨ Twins E j x)) ∧
  (∀ t, Cuts E (fun j => Member E j t)) ∧
  (∀ x y, Cuts E (fun j => Related E j x ∨ Related E j y))

local macro "profile_cuts" : tactic =>
  `(tactic| repeat' first
    | apply Written.mem | apply Written.related | apply Written.agree | apply Written.edge
    | apply Written.conj | apply Written.disj | apply Written.negative | apply Written.both
    | apply Written.arrow | apply Written.univ | apply Written.someVar)

theorem basis_available : AvailableCuts (V := V) Basis := by
  unfold Basis
  refine AvailableCuts.and ?_ (AvailableCuts.and ?_ (AvailableCuts.and ?_
    (AvailableCuts.and ?_ (AvailableCuts.and ?_ (AvailableCuts.and ?_ ?_)))))
  · apply cut2
    unfold Diamond
    profile_cuts
  · apply cut1
    unfold Invariant Twins
    profile_cuts
  · apply cut1
    unfold Invariant Twice
    profile_cuts
  · apply cut1
    unfold Invariant Match
    profile_cuts
  · apply cut2
    unfold Twins
    profile_cuts
  · apply cut1
    profile_cuts
  · apply cut2
    profile_cuts

end Profile

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
