module

public import Cardinals.Triples.NumInitial

/-!
# Preservation of addition and multiplication along the source copy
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

def Large (N : V) := ∀ i : ℕ, (i : V) ≤ N

namespace ArithmeticModel

variable (large : Large N)
include large

def Graph (f : A.system.world.Sets → A.system.world.Sets → A.system.world.Sets) (z x y : V) :=
  A.number z = f (A.number x) (A.number y)

theorem graph_def (f : A.system.world.Sets → A.system.world.Sets → A.system.world.Sets)
    (φ : SetTheorySemisentence 3)
    (spec : ∀ u v w : A.system.world.Sets, (A.system.world.Sets ⊧/![u,v,w] φ) ↔ u = f v w) :
    ℒₒᵣ-relation₃ (A.Graph f) := by
  have := A.address_def
  have := A.model.truth.defined
  let Q (z x y : V) := S ⌜φ⌝ (3 : ℕ)
    (prepend (address P z) (prepend (address P x) (prepend (address P y) 0)))
  have d : ℒₒᵣ-relation₃ Q := by unfold Q; definability
  apply d.of_iff
  intro b
  have rep := ((A.one (A.marked (b 2)).2 0).push (A.marked (b 1)).2).push (A.marked (b 0)).2
  have bd : (⌜φ⌝ : V)+((3 : ℕ) : V) ≤ N := by
    rw [Sentence.quote_eq_encode,← Nat.cast_add]
    exact large _
  exact ((A.model.truth.standard φ rep bd).trans (spec _ _ _)).symm

theorem number_add (n m : V) : A.number (n+m) = plus (A.number n) (A.number m) := by
  have := A.graph_def large plus plusSpec.resultDef (by intro u v w; simp)
  have d : ℒₒᵣ-predicate[V] (fun i => A.Graph plus (i+m) i m) := by definability
  refine Descent.induction (P := fun i => A.number (i+m) = plus (A.number i) (A.number m))
    d ?_ ?_ n
  · rw [zero_add,A.number_zero,plus_zero]
  intro i h
  rw [show i+1+m = i+m+1 by rw [add_right_comm],A.number_succ,A.number_succ,
    plus_succ (A.number_mem _),h]

theorem number_mul (n m : V) : A.number (n*m) = times (A.number n) (A.number m) := by
  have := A.graph_def large times timesSpec.resultDef (by intro u v w; simp)
  have d : ℒₒᵣ-predicate[V] (fun i => A.Graph times (i*m) i m) := by definability
  refine Descent.induction (P := fun i => A.number (i*m) = times (A.number i) (A.number m))
    d ?_ ?_ n
  · rw [zero_mul,A.number_zero,times_zero]
  intro i h
  rw [add_mul,one_mul,A.number_add large,A.number_succ,times_succ (A.number_mem _),h]

end ArithmeticModel

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
