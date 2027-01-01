module

public import Cardinals.Triples.OneColumnSeeds
public import Cardinals.Triples.PhysicalCell

/-!
# Strict cells at the paired anchors

Keep one extra edge before S. The old cutoff and its image can
then have the same strict boundary. The cell with boundary S₆ and
coordinates from O lies above every cell with coordinates from S.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.OneColumn
open Code Code.Internal IsMapping Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Preserve the intermediate column instead of collapsing the two
initial edges. The height and the requested length can be nonstandard. -/
theorem strict_seed (hc : V↓[ℒₒᵣ] ⊧ C) (h l : V) :
    ∃ g e s B : V, ∃ t : Valid false g e s, ∃ A S x T W,
      Edge t h B A ∧ Edge t h A S ∧ Pair t h l S x T W := by
  let m := max h (l+1+1+1+1)
  have pos : 0 < m := lt_of_lt_of_le
    (lt_of_le_of_lt zero_le (lt_add_one (l+1+1+1))) (le_max_right _ _)
  obtain ⟨_,bad | ⟨g,_,e,_,s,_,B,_,Z,_,d⟩⟩ := (OneColumn.sentence_iff.mp hc) m
  · exact (pos.ne' bad).elim
  obtain ⟨A,S,x,T,W,c,step,pair,_⟩ := d.prepare (h := h) (le_max_left _ _) l 1
    (le_max_right _ _)
  refine ⟨g,e,s,B,d.1,A,S,x,T,W,?_,step,pair⟩
  obtain ⟨_,p,rfl,rfl⟩ := c
  exact p.2 _ _ _root_.zero_lt_one le_rfl

end Cardinals.Triples.OneColumn

namespace Cardinals.Triples.Selection.Bounded.Store.PhysicalCell
open Code Code.Internal IsMapping Language GroundCode

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {g e s B A S O T h : M} {t : Valid false g e s}

def sameSix (t : Valid false g e s) (c d : M) :=
  ∀ i ≤ 5, t.table.tie (point t (π₂ c) i) (point t (π₂ d) i)

/-- The upper witness is named together with the cutoffs. All three
are eligible already. No claim that the first lies below the second. -/
theorem strict_cells (L y Y : M) (height : 5 < h) (before : Edge t h B A)
    (prior : Edge t h A S) (first : Edge t h S O) (next : Edge t h O T) :
    let w := Guard.pack h L g e s B T y Y
    placement w ⟪A,S⟫ ∧ placement w ⟪A,O⟫ ∧
      ∃ z, placement w z ∧ sameSix t z ⟪A,O⟫ ∧
        ∀ c, sameSix t c ⟪A,S⟫ → below w c z := by
  have high := lt_iff_succ_le.mp height
  have low := before.gap
  have into := first.trans next
  have start := prior.sep zero_le zero_le
  have mid := first.sep high zero_le
  have last := next.sep height.le zero_le
  have anchor := first.source.strict (lt_add_one 5) high
  obtain ⟨U,hu⟩ := constant_array (zget S (5+1)) 1
  have eq : point t U 0 = point t S (5+1) := by
    have mem : zget U 0 ∈ s := by
      rw [hu 0 _root_.zero_lt_one]
      exact first.source.mem high
    exact Subtype.ext ((point_val t mem).trans
      ((hu 0 _root_.zero_lt_one).trans (first.source.val high).symm))
  dsimp only
  refine ⟨?_,?_,⟪U,O⟫,?_,?_,?_⟩
  · rw [placement,valid_iff t,eligible_iff t]
    simp only [pi₁_pair,pi₂_pair]
    exact ⟨⟨low,start,first.source.truncate height.le,into.sep height.le zero_le⟩,
      height,into.at_pos (lt_add_one 5) high⟩
  · rw [placement,valid_iff t,eligible_iff t]
    simp only [pi₁_pair,pi₂_pair]
    exact ⟨⟨low,(prior.trans first).sep zero_le zero_le,next.source.truncate height.le,last⟩,
      height,next.at_pos (lt_add_one 5) high⟩
  · rw [placement,valid_iff t,eligible_iff t]
    simp only [pi₁_pair,pi₂_pair,eq]
    exact ⟨⟨(before.trans prior).sep le_rfl high,mid,next.source.truncate height.le,last⟩,
      height,next.at_pos (lt_add_one 5) high⟩
  · intro i _
    simp only [pi₂_pair]
    exact t.table.tie_refl _
  intro c same
  have top := (same 5 le_rfl).1
  rw [pi₂_pair] at top
  rw [below_iff t,pi₁_pair,eq]
  exact t.table.lt_of_le_of_lt top anchor

end Cardinals.Triples.Selection.Bounded.Store.PhysicalCell
end