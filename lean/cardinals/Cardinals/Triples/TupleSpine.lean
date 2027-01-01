module

public import Cardinals.Triples.TupleChecked

/-!
# The prefix of a positive cell

Tag 5 is its first coordinate. Tag 6 stores the whole prefix.
Representatives of its action images need only be tied for the
position argument.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 2000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace Cell
open Signs
variable {w : V} (t : Valid false (graph w) (unit w) (carrier w))

variable (k : V)

def spine (a : V) := LabelsPA.fieldAt a 6

instance spine_def : ℒₒᵣ-function₁[V] spine := by
  unfold spine
  apply DefinableFunction₂.comp (F := LabelsPA.fieldAt) <;> infer_instance

def Shape (x a : V) :=
  Sole a 6 (spine a) ∧ Column t k (spine a) ∧ Sole a 5 (coord t (spine a) 0) ∧
    level w (π₁ a) (coord t (spine a) k) ∧ leq w (boundary a) (coord t (spine a) 0) ∧
    ∀ f y, Live w f x y → ∀ i ≤ k,
      level w (zget f (coord t (spine a) i)) (coord t (spine (jump w f x y a)) i)

theorem shape_def : ℒₒᵣ-relation (Shape t k) := by
  unfold Shape
  apply Definable.and
  · apply DefinableRel₃.comp (P := Sole)
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := spine); infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Column t)
    · infer_instance
    apply DefinableFunction₁.comp (F := spine); infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := Sole)
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := coord t)
    · apply DefinableFunction₁.comp (F := spine); infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := level)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₂.comp (F := coord t)
    · apply DefinableFunction₁.comp (F := spine); infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := leq)
    · infer_instance
    · apply DefinableFunction₁.comp (F := boundary); infer_instance
    apply DefinableFunction₂.comp (F := coord t)
    · apply DefinableFunction₁.comp (F := spine); infer_instance
    infer_instance
  apply Definable.all
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₄.comp (P := Live) <;> infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
  apply DefinableRel₃.comp (P := level)
  · infer_instance
  · apply DefinableFunction₂.comp (F := zget)
    · infer_instance
    apply DefinableFunction₂.comp (F := coord t)
    · apply DefinableFunction₁.comp (F := spine); infer_instance
    infer_instance
  apply DefinableFunction₂.comp (F := coord t)
  · apply DefinableFunction₁.comp (F := spine)
    apply DefinableFunction₅.comp (F := jump) <;> infer_instance
  infer_instance

def shaped (d : LabelsPA.Filter V) : LabelsPA.Filter V where
  test W s x a := Shape t k x a ∧ ¬leq w (π₁ a) (base w) ∧ d.test W s x a
  arith := by
    have := shape_def t k
    have := d.arith
    apply Definable.and
    · apply DefinableRel.comp (P := Shape t k) <;> infer_instance
    apply Definable.and
    · apply Definable.not
      apply DefinableRel₃.comp (P := leq)
      · infer_instance
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      apply DefinableFunction₁.comp (F := base); infer_instance
    apply DefinableRel₄.comp (P := d.test) <;> infer_instance

theorem Shape.push {b x y : Labels (carrier w)} {a : V}
    (hb : b.val = base w) (sh : Shape t k x a) (f : Action t b)
    (xy : t.table.le (f.fn x) y) (vy : y ≠ t.table.e) :
    f.Sends k (spine a) (spine (jump w (code w f.length f.code) x y a)) := by
  intro i ik
  have rel := sh.2.2.2.2.2 _ _ (live_of hb f xy vy) i ik
  unfold coord at rel
  rw [eval_action f (point t (spine a) i)] at rel
  exact (t.rep.tied _ _).mp rel

theorem same {x a c : V} (p : Better x a c) : spine a = spine c :=
  p.field (i := 6) (by
    rw [show (6 : V) = 4+1+1 by norm_num]
    exact (lt_add_one _).le.trans (lt_add_one _).le)

end Cell

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end