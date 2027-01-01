module

public import Cardinals.Triples.CapJoint
public import Cardinals.Triples.WireCode

/-!
# The guard leaves the numerical successor test unchanged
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

/-- The extra disjunct is impossible when the second name is a
predecessor of the first, even if the first name is positive. -/
theorem mixed_of_reverse (hu : A.L.valid (point A.t T 0) u) (hv : A.L.valid (point A.t T 0) v)
    (mem : A.other.pos.holds T ⟪v,u⟫) :
    mixed A ⟪u,v⟫ ↔ A.truth ⟪u,v⟫ := by
  rw [mixed,pi₁_pair,pi₂_pair,inside_iff A hu hv]
  exact or_iff_left fun h => h.2 (A.t.table.le_trans
    (spine_bound A hv h.1) (lower A hv hu mem))

theorem hop_iff (eq : A.rel = Named.Raw.Wire.rel)
    (hu : usable A T u) (hv : usable A T v) :
    mixed A ⟪u,v⟫ ∧ A.other.pos.holds T ⟪v,u⟫ ↔
    ∃ k, A.Number T (k+1) u ∧ A.Number T k v := by
  have step (bot : π₁ u = base A.w) :
      A.other.pos.holds T ⟪v,u⟫ ↔
      π₁ v = base A.w ∧ LabelsPA.fieldAt v 5 < LabelsPA.fieldAt u 5 := by
    have low : π₁ (π₂ ⟪v,u⟫) = base A.w := by rwa [pi₂_pair]
    simpa only [Cell.smaller,pi₁_pair,pi₂_pair] using
      (Cell.numerical A.t 5 A.B A.H A.hb (plain V) A.h (S := T) low).1
  constructor
  · rintro ⟨hit,mem⟩
    have h := (mixed_of_reverse A hu.1 hv.1 mem).mp hit
    simp only [Trial.truth,Cell.arithmetic,pi₁_pair,pi₂_pair,eq] at h
    exact ⟨_,⟨hu.1,hu.2,h.1,(Named.Raw.Wire.step _ _).mp ⟨h.2.2,((step h.1).mp mem).2⟩⟩,
      hv.1,hv.2,h.2.1,rfl⟩
  rintro ⟨k,x,y⟩
  refine ⟨(on_numbers A x y).mpr ?_,(step x.2.2.1).mpr ⟨y.2.2.1,?_⟩⟩
  · rw [eq]
    exact ((Named.Raw.Wire.step _ _).mpr rfl).1
  rw [x.2.2.2,y.2.2.2]
  exact lt_add_one _

end Window
end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
