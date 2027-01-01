module

public import Cardinals.Triples.CapCompare

/-!
# Strict inclusion of the two regions and closure under raw predecessors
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

/-- A bottom second argument retains the numerical interpretation. -/
theorem on_numbers (hu : A.Number T m u) (hv : A.Number T n v) :
    mixed A ⟪u,v⟫ ↔ A.rel m n := by
  simp only [mixed,inside,Trial.truth,Cell.arithmetic,pi₁_pair,pi₂_pair,hu.2.2.1,hv.2.2.1,
    hu.2.2.2,hv.2.2.2,ne_eq,not_true_eq_false,false_and,or_false,true_and]

theorem below_base (av : Available A.t A.H A.h A.B S) (mark : Marks A T S a)
    (hu : A.L.valid (point A.t T 0) u) (num : π₁ u = base A.w) :
    mixed A ⟪u,a⟫ := by
  have eq : topOf A hu = point A.t A.B A.H := Subtype.ext (num.trans A.hb.symm)
  rw [mark_iff A mark hu,eq]
  exact av.start

theorem irreflexive (mark : Marks A T S a) : ¬mixed A ⟪a,a⟫ := by
  rw [mark_iff A mark mark.1.1]
  exact fun lt => lt (A.t.table.le_trans (mark.2.2 0 zero_le).1
    (spine_bound A mark.1.1 mark.2.1))

theorem middle (first : Edge A.t A.h S O) (sm : Marks A T S a) (lg : Marks A T O d) :
    mixed A ⟪a,d⟫ := by
  have sh := Cell.shape_of A.t 5 A.B A.H A.hb (plain V) A.h sm.1.1 sm.2.1
  have tie := (A.t.rep.tied (topOf A sm.1.1) (point A.t (Cell.spine a) 5)).mp sh.2.2.2.1
  rw [mark_iff A lg sm.1.1]
  exact A.t.table.lt_of_le_of_lt (A.t.table.le_trans tie.1 (sm.2.2 5 le_rfl).2)
    (first.sep ((lt_add_one _).le.trans A.high) zero_le)

theorem nested (first : Edge A.t A.h S O) (sm : Marks A T S a) (lg : Marks A T O d)
    (hu : A.L.valid (point A.t T 0) u) (insideA : mixed A ⟪u,a⟫) : mixed A ⟪u,d⟫ :=
  (mark_iff A lg hu).mpr
    (A.t.table.lt_trans ((mark_iff A sm hu).mp insideA) (first.sep zero_le zero_le))

theorem lower (hu : A.L.valid (point A.t T 0) u) (hv : A.L.valid (point A.t T 0) v)
    (mem : A.other.pos.holds T ⟪u,v⟫) : A.t.table.le (topOf A hu) (topOf A hv) := by
  rcases mem with ⟨bot,num⟩ | ⟨pos,z,_,hit⟩
  · have eq : topOf A hu = topOf A hv := Subtype.ext (by
      change π₁ u = π₁ v
      simpa only [pi₁_pair,pi₂_pair] using num.1.trans bot.symm)
    rw [eq]
    exact A.t.table.le_refl _
  rw [pi₂_pair] at pos
  have sh := Cell.shape_of A.t 5 A.B A.H A.hb (plain V) A.h hv pos
  have ans : Answer A.w v 2 ⟪coord A.t T 1,coord A.t T (1+1),z,u⟫ := by
    change Answer A.w (π₁ (Cell.atZero ⟪u,v⟫ z)) 2
      ⟪coord A.t T 1,coord A.t T (1+1),π₁ (π₂ (Cell.atZero ⟪u,v⟫ z)),π₂ (π₂ (Cell.atZero ⟪u,v⟫ z))⟫ at hit
    simpa only [Cell.atZero,pi₁_pair,pi₂_pair] using hit
  have outside : ¬leq A.w (boundary v) (π₁ u) := by
    rcases ans with ⟨_,bad⟩ | ⟨out,_⟩
    · exact (ne_of_lt Syntax.lt2 bad).elim
    simp only [Outside,pi₁_pair,pi₂_pair] at out
    exact fun yes => out (.inr yes)
  let b : Labels (carrier A.w) := ⟨boundary v,((raw A).ordered.coherent A.t hv).1⟩
  have lt : A.t.table.lt (topOf A hu) b := fun e => outside ((A.t.rep.le b (topOf A hu)).mpr e)
  exact A.t.table.le_trans (A.t.table.le_of_lt lt) (A.t.table.le_trans
    ((A.t.rep.le b (point A.t (Cell.spine v) 0)).mp sh.2.2.2.2.1) (spine_bound A hv pos))

theorem closed (mark : Marks A T S a) (hu : A.L.valid (point A.t T 0) u)
    (hv : A.L.valid (point A.t T 0) v) (mem : A.other.pos.holds T ⟪u,v⟫)
    (old : mixed A ⟪v,a⟫) : mixed A ⟪u,a⟫ :=
  (mark_iff A mark hu).mpr
    (A.t.table.lt_of_le_of_lt (lower A hu hv mem) ((mark_iff A mark hv).mp old))

end Window
end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
