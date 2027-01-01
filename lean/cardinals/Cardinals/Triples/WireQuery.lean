module

public import Cardinals.Triples.PowerNumber
public import Cardinals.Triples.BoundedPick

/-!
# The three arithmetic tests on source values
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

def vacant (y v : V) :=
  ¬∃ i < v, (π₁ y = 0 ∧ Selection.Bounded.hit true (π₁ (π₂ y)) (π₂ (π₂ y)) i) ∨
    (π₁ y ≠ 0 ∧ Selection.Bounded.hit false (π₁ (π₂ y)) (π₂ (π₂ y)) i)

/-- At u = 0 test absence of a hit. Above zero the order of the last
two arguments distinguishes the two arithmetic graphs. -/
def query (y u v : V) :=
  (u = 0 ∧ vacant y v) ∨
  (u ≠ 0 ∧ u ≤ v ∧ v = u+y) ∨
  (v < u ∧ u = v*y+v+1)

theorem vacant_def : ℒₒᵣ-relation[V] vacant := by
  unfold vacant
  apply Definable.not
  apply Definable.exs
  apply Definable.and
  · definability
  apply Definable.or <;> apply Definable.and
  · definability
  · have := Selection.Bounded.hit_def (M := V) true
    apply DefinableRel₃.comp (P := Selection.Bounded.hit true) <;> definability
  · definability
  have := Selection.Bounded.hit_def (M := V) false
  apply DefinableRel₃.comp (P := Selection.Bounded.hit false) <;> definability

theorem query_def : ℒₒᵣ-relation₃[V] query := by
  have := vacant_def (V := V)
  unfold query
  apply Definable.or
  · apply Definable.and
    · definability
    apply DefinableRel.comp (P := vacant) <;> definability
  definability

theorem query_zero (y v : V) : query y 0 v ↔ vacant y v := by
  simp [query,not_lt_of_ge (zero_le : (0 : V) ≤ v)]

theorem query_plus (y x z : V) (h : x ≤ z) : query y (x+1) (z+1) ↔ z = x+y := by
  have le := add_le_add h (le_refl (1 : V))
  have ne := (zero_le.trans_lt (lt_add_one x)).ne'
  simp only [query,ne,le,not_lt_of_ge le,add_right_comm x 1 y]
  simp

theorem query_times (y x z : V) : query y (z+x+1) x ↔ z = x*y := by
  have lt : x < z+x+1 := le_add_self.trans_lt (lt_add_one _)
  simp [query,lt,not_le_of_gt lt,(zero_le.trans_lt lt).ne']

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
