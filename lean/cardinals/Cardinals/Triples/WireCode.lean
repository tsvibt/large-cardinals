module

public import Cardinals.Triples.WireQuery

/-!
# Encoding pairs and three-input queries in one binary atom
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

namespace Wire

def block (n : V) := n+n+n+1+1+1
def code (x y : V) := block ⟪x,y⟫

def payload (b : V) :=
  ∃ y u v, b = code (code y u) v ∧ Profile.Bottom.query y u v

def data (a b : V) :=
  (∃ x y, a = x+1 ∧ b = code x y) ∨
  (∃ x y, a = y+1 ∧ b = code x y+1) ∨
  (a = 0 ∧ payload b)

def rel (a b : V) := a = b+1 ∨ (a < b ∧ data a b)

theorem block_def : ℒₒᵣ-function₁[V] block := by unfold block; definability
theorem code_def : ℒₒᵣ-function₂[V] code := by
  have := block_def (V := V)
  unfold code
  apply DefinableFunction₁.comp (F := block)
  definability

theorem payload_def : ℒₒᵣ-predicate[V] payload := by
  have := code_def (V := V)
  have := Profile.Bottom.query_def (V := V)
  unfold payload
  apply Definable.exs
  apply Definable.exs
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₂.comp (F := code)
    · apply DefinableFunction₂.comp (F := code) <;> infer_instance
    infer_instance
  apply DefinableRel₃.comp (P := Profile.Bottom.query) <;> infer_instance

theorem data_def : ℒₒᵣ-relation[V] data := by
  have := code_def (V := V)
  have := payload_def (V := V)
  unfold data
  apply Definable.or
  · definability
  apply Definable.or
  · definability
  apply Definable.and
  · definability
  apply DefinablePred.comp (P := payload)
  infer_instance

theorem rel_def : ℒₒᵣ-relation[V] rel := by
  have := data_def (V := V)
  unfold rel
  apply Definable.or
  · definability
  apply Definable.and
  · definability
  apply DefinableRel.comp (P := data) <;> infer_instance

theorem step (x y : V) : rel x y ∧ y < x ↔ x = y+1 := by
  refine ⟨fun h => h.1.resolve_right fun t => (not_lt_of_ge h.2.le) t.1,?_⟩
  rintro rfl
  exact ⟨.inl rfl,lt_add_one _⟩

theorem forward (x y : V) : rel x y ∧ x < y ↔ x < y ∧ data x y := by
  refine ⟨fun h => h.1.resolve_left ?_,fun h => ⟨.inr h,h.1⟩⟩
  rintro rfl
  exact not_lt_of_ge (lt_add_one _).le h.2

end Wire

def Hop (P : V → Prop) (i j : V) := interp P 0 i j ∧ interp P 1 j i
def Tagged (P : V → Prop) (j : V) := ∃ i, Hop P i j

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
