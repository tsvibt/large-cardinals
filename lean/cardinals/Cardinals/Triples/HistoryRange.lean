module

public import Cardinals.Triples.RetainTest

/-!
# Choosing labels whose boundary covers every earlier stage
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
variable (A : Trial V)

variable {s C J I P Q E G R L Y' : V}

def marked (x i a : V) :=
  level A.w (coord A.t (pastAt A.h x i) 5) (π₁ a) ∧
    ∀ j < i, ¬leq A.w (boundary a) (coord A.t (pastAt A.h x j) 5)

theorem marked_def (x : V) : ℒₒᵣ-relation (marked A x) := by
  have := past_def A.h x
  unfold marked
  apply Definable.and
  · apply DefinableRel₃.comp (P := level)
    · infer_instance
    · apply DefinableFunction₂.comp (F := coord A.t)
      · apply DefinableFunction₁.comp (F := pastAt A.h x); infer_instance
      infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply Definable.not
  apply DefinableRel₃.comp (P := leq)
  · infer_instance
  · apply DefinableFunction₁.comp (F := boundary); infer_instance
  apply DefinableFunction₂.comp (F := coord A.t)
  · apply DefinableFunction₁.comp (F := pastAt A.h x); infer_instance
  infer_instance

theorem mark_of_cut (old : ∀ j < i, Edge A.t A.h (pastAt A.h x j) X)
    (ha : A.L.valid (point A.t S 0) a)
    (cut : level A.w (coord A.t X 0) (boundary a))
    (topTie : level A.w (coord A.t (pastAt A.h x i) 5) (π₁ a)) :
    marked A x i a := by
  refine ⟨topTie,?_⟩
  intro j hj bad
  have lower := (old j hj).sep ((lt_add_one (5 : V)).le.trans A.high) zero_le
  have mem := ((raw A).ordered.coherent A.t ha).1
  let u := point A.t (pastAt A.h x j) 5
  let v := point A.t X 0
  exact lower ((A.t.rep.le v u).mp
    ((A.t.2.2.2 _ v.property _ mem _ u.property).2 cut.1 bad))

def fenced (N D b x i r : V) :=
  ∀ c n, allowedCode N c n → ∀ q, readyAt A D (pastAt A.h x i) n q →
    marked A x i (zget r ⟪c,n,q⟫) ∧ Durable A D b c n (putAt A.h x i)
      (moveOld A D (pastAt A.h x i) (putAt A.h x i) n q) (zget r ⟪c,n,q⟫)

theorem fenced_def (N D b x : V) : ℒₒᵣ-relation (fenced A N D b x) := by
  have := past_def A.h x
  have := put_def A.h x
  have := moveOld_def A D
  have := ready_def A D
  have := allowedCode_def N
  have := marked_def A x
  have := durable_def A D b
  unfold fenced
  iterate 2 apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := allowedCode N) <;> infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₃.comp (P := readyAt A D)
    · apply DefinableFunction₁.comp (F := pastAt A.h x); infer_instance
    · infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := marked A x)
    · infer_instance
    apply DefinableFunction₂.comp (F := zget)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply DefinableRel₅.comp (P := Durable A D b)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₁.comp (F := putAt A.h x); infer_instance
  · apply DefinableFunction₄.comp (F := moveOld A D)
    · apply DefinableFunction₁.comp (F := pastAt A.h x); infer_instance
    · apply DefinableFunction₁.comp (F := putAt A.h x); infer_instance
    · infer_instance
    infer_instance
  apply DefinableFunction₂.comp (F := zget)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair) <;> infer_instance

def mobile (D b U T i a : V) :=
  Durable A D b (π₁ i) (π₁ (π₂ i)) T (shifted A D U T i) a

theorem mobile_def (D b U T : V) : ℒₒᵣ-relation (mobile A D b U T) := by
  have := shifted_def A D U T
  have := durable_def A D b
  unfold mobile
  apply DefinableRel₅.comp (P := Durable A D b)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  · infer_instance
  · apply DefinableFunction₁.comp (F := shifted A D U T); infer_instance
  infer_instance

theorem mobile_iff (D b U T c n q a : V) :
    mobile A D b U T ⟪c,n,q⟫ a ↔ Durable A D b c n T (moveOld A D U T n q) a := by
  simp only [mobile,shifted,pi₁_pair,pi₂_pair]
  exact Iff.rfl

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
