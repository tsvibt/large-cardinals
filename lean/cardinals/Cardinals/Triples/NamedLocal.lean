module

public import Cardinals.Triples.NamedSettle

/-!
# Recognizing conditions after the trial and compiler are fixed
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 3500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace Prior
open Records OnePair ArithmeticRecord SavedRecord Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax

variable {w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y : V}

namespace TrialOrder
namespace Named

variable {s P E G J I L M : V} {A : Trial V}

namespace Tokens
variable {R : V → V → Prop} {C : Condition V m s} {F₀ : Page V}

/-- Only T, E and I vary in this test. No uniformity in the trial,
the compiler, its width parameter, or the codes of the old records. -/
def Local (C : Condition V m s) := ∀ (A : Trial V) (D b P : V),
  ℒₒᵣ-relation₃[V] fun T E I => C.holds A D b ⟨T,P,E,I⟩

theorem names_def (A : Trial V) (s : V) : ℒₒᵣ-relation (Names A s) := by
  have := usable_def A
  unfold Names
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply DefinableRel.comp (P := usable A)
  · infer_instance
  apply DefinableFunction₂.comp (F := zget) <;> infer_instance

theorem number_def (A : Trial V) : ℒₒᵣ-relation₃ A.Number := by
  have := A.L.defined
  have := A.E.defined
  unfold Trial.Number
  apply Definable.and
  · apply DefinableRel.comp (P := A.L.valid)
    · apply DefinableFunction₂.comp (F := coord A.t) <;> infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := A.E.holds) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₂.comp (F := LabelsPA.fieldAt) <;> infer_instance
  infer_instance

open Classical in
def refers (s I z a : V) :=
  a = zget I (if π₁ z = 0 then π₂ z else s+1+π₂ z)

theorem refers_def (s : V) : ℒₒᵣ-relation₃ (refers s) := by
  have d : ℒₒᵣ-relation₃[V] (fun I z a =>
      (π₁ z = 0 ∧ a = zget I (π₂ z)) ∨
      (¬π₁ z = 0 ∧ a = zget I (s+1+π₂ z))) := by
    apply Definable.or
    all_goals
      apply Definable.and
      · try apply Definable.not
        apply DefinableRel.comp (P := Eq)
        · apply DefinableFunction₁.comp (F := pi₁); infer_instance
        infer_instance
      apply DefinableRel.comp (P := Eq)
      · infer_instance
      apply DefinableFunction₂.comp (F := zget)
      · infer_instance
      try
        apply DefinableFunction₂.comp (F := (· + ·))
        · infer_instance
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
  refine d.of_iff ?_
  intro v
  simp only [refers]
  split <;> simp_all

theorem initial_local (s m : V) (P : V → V) (req : ∀ D, RequestsAt N s m D (P D)) :
    Local (initial s m P req) := by
  intro M D b G
  have := number_def M
  have := labelOf_def (V := V)
  have := tupleOf_def (V := V)
  have := refAt_def (P D)
  have := depthOf_def (P D)
  have := refers_def s
  change ℒₒᵣ-relation₃[V] (fun T E I =>
    (∀ i ≤ s, M.Number T i (zget I i)) ∧ ∀ i < m,
      zget G i = zget (P D) i ∧ labelOf E i = zget I (s+1+i) ∧
      ∀ j < width D (depthOf (P D) i), refers s I (refAt (P D) i j) (item (tupleOf E i) j))
  apply Definable.and
  · apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    apply DefinableRel₃.comp (P := M.Number)
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    all_goals apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₂.comp (F := labelOf) <;> infer_instance
    apply DefinableFunction₂.comp (F := zget)
    · infer_instance
    apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·))
    · infer_instance
    apply DefinableFunction₂.comp (F := width)
    · infer_instance
    apply DefinableFunction₁.comp (F := depthOf (P D)); infer_instance
  apply DefinableRel₃.comp (P := refers s)
  · infer_instance
  · apply DefinableFunction₂.comp (F := refAt (P D)) <;> infer_instance
  apply DefinableFunction₂.comp (F := item)
  · apply DefinableFunction₂.comp (F := tupleOf) <;> infer_instance
  infer_instance


end Tokens
end Named
end TrialOrder
end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
