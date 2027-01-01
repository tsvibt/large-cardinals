module

public import Cardinals.Triples.PriorPredecessor
public import Cardinals.Triples.OnePairCut

/-!
# Using the first coordinate of a positive label to delimit a region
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

namespace Window
variable {s C J I P Q E G R L O : V}

/-- The second name must be positive. Its first spine coordinate serves
as a strict cutoff for the top of the first name. -/
def inside (w u v : V) :=
  π₁ v ≠ base w ∧ ¬leq w (LabelsPA.fieldAt v 5) (π₁ u)

instance inside_def : ℒₒᵣ-relation₃[V] inside := by
  unfold inside
  apply Definable.and
  · apply Definable.not
    apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := base); infer_instance
  apply Definable.not
  apply DefinableRel₃.comp (P := leq)
  · infer_instance
  · apply DefinableFunction₂.comp (F := LabelsPA.fieldAt) <;> infer_instance
  apply DefinableFunction₁.comp (F := pi₁); infer_instance

variable {X₀ Y₀ : Labels (carrier A.w)}

theorem top_in (ha : A.L.valid X₀ a) : π₁ a ∈ carrier A.w :=
  (((raw A).ordered.signed.checked.valid_iff _ _ _).mp ha).2.1

def topOf (ha : A.L.valid X₀ a) : Labels (carrier A.w) := ⟨π₁ a,top_in A ha⟩

theorem spine_bound (ha : A.L.valid X₀ a) (pos : π₁ a ≠ base A.w) :
    A.t.table.le (point A.t (Cell.spine a) 0) (topOf A ha) := by
  have sh := Cell.shape_of A.t 5 A.B A.H A.hb (plain V) A.h ha pos
  exact A.t.table.le_trans (sh.2.1.mono zero_le le_rfl)
    ((A.t.rep.le (point A.t (Cell.spine a) 5) (topOf A ha)).mp sh.2.2.2.1.2)

theorem inside_iff (hu : A.L.valid X₀ u) (hv : A.L.valid X₀ v) :
    inside A.w u v ↔ π₁ v ≠ base A.w ∧
      A.t.table.lt (topOf A hu) (point A.t (Cell.spine v) 0) := by
  refine and_congr_right fun pos => ?_
  have sh := Cell.shape_of A.t 5 A.B A.H A.hb (plain V) A.h hv pos
  rw [field_eq sh.2.2.1]
  exact not_congr (A.t.rep.le (point A.t (Cell.spine v) 0) (topOf A hu))

theorem top_move (hu : A.L.valid X₀ u) (f : Action A.t (point A.t A.B A.H))
    (xy : A.t.table.le (f.fn X₀) Y₀) (vy : Y₀ ≠ A.t.table.e) :
    A.t.table.tie (topOf A (A.L.push_valid f hu xy vy)) (f.fn (topOf A hu)) := by
  have eq := ((raw A).ordered.signed.stable A.t hu _ _ (live_of A.hb f xy vy)).1
  change level A.w (π₁ (A.L.push f X₀ Y₀ u)) (zget (code A.w f.length f.code) (topOf A hu)) at eq
  rw [eval_action f (topOf A hu)] at eq
  exact (A.t.rep.tied _ _).mp eq

theorem inside_move (hu : A.L.valid X₀ u) (hv : A.L.valid X₀ v)
    (f : Action A.t (point A.t A.B A.H))
    (xy : A.t.table.le (f.fn X₀) Y₀) (vy : Y₀ ≠ A.t.table.e) :
    inside A.w (A.L.push f X₀ Y₀ u) (A.L.push f X₀ Y₀ v) ↔ inside A.w u v := by
  have newV := A.L.push_valid f hv xy vy
  have old := Cell.is_base A.t 5 A.B A.H A.hb (plain V) A.h hv f xy vy
  rw [inside_iff A (A.L.push_valid f hu xy vy) newV,inside_iff A hu hv,ne_eq,old]
  refine and_congr_right fun pos => ?_
  have sh := Cell.shape_of A.t 5 A.B A.H A.hb (plain V) A.h hv pos
  have mark := Cell.Shape.push A.t 5 A.hb sh f xy vy 0 zero_le
  have top := top_move A hu f xy vy
  have newShape := Cell.shape_of A.t 5 A.B A.H A.hb (plain V) A.h newV (mt old.mp pos)
  have live := A.t.table.tie_ne mark (newShape.2.1.start)
  constructor
  · intro less bad
    exact less (A.t.table.le_trans mark.2 (A.t.table.le_trans (f.map.le bad) top.2))
  exact fun h => A.t.table.lt_of_le_of_lt top.1 (A.t.table.lt_of_lt_of_le
    (f.map.strict h live) mark.1)

end Window
end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
