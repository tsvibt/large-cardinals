module

public import Cardinals.GreedyWords.Size
public import Mathlib.SetTheory.Cardinal.Regular

/-! The §4 alphabet and the half-open intervals, including the final cut. -/

@[expose] public section

namespace Cardinals.GreedyWords
noncomputable section
open Cardinal Ordinal Order Set
universe u

/-- Work on the actual ordinal subtype. Its cardinal is a universe lift. -/
theorem sizes_Iio {κ : Cardinal.{u}} (h : κ.IsInaccessible) : Sizes (Iio κ.ord) := by
  let := h.isRegular.isRegularCardinalOrder_Iio
  have size : #(Iio κ.ord) = Cardinal.lift.{u+1} κ := by rw [cardinalMk_Iio, card_ord]
  have inf : ℵ₀ ≤ #(Iio κ.ord) := by
    rw [size, ← Cardinal.lift_aleph0.{u+1,u}, Cardinal.lift_le]
    exact h.aleph0_lt.le
  have small (a : Iio κ.ord) : #(Iic a) < #(Iio κ.ord) :=
    mk_Iic_lt a ord_cardinalMk inf
  constructor
  · apply (Cardinal.le_def _ _).mp
    simp only [mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self inf, le_refl]
  · intro a
    apply (Cardinal.le_def _ _).mp
    have sq : #(Iic a × Iic a) < Cardinal.lift.{u+1} κ := by
      rw [← size, mk_prod, Cardinal.lift_id]
      exact Cardinal.mul_lt_of_lt inf (small a) (small a)
    obtain ⟨b,hb,e⟩ := Cardinal.lt_lift_iff.mp sq
    change #(Set (Iic a × Iic a)) ≤ #(Iio κ.ord)
    rw [mk_set, size, ← e, ← Cardinal.lift_two.{u+1,u}, ← Cardinal.lift_power,
      Cardinal.lift_le]
    exact (h.isStrongPrelimit hb).le
  · intro a g
    by_contra! unbounded
    have cofinal : IsCofinal (g '' Iic a) := by
      intro b
      obtain ⟨j,hj,hb⟩ := unbounded b
      exact ⟨g j, ⟨j,hj,rfl⟩, hb⟩
    have bad := (Order.cof_le cofinal).trans (mk_image_le)
    rw [Order.cof_eq_cardinalMk] at bad
    exact (small a).not_ge bad

/-- Index by the upper endpoints. There are exactly m, the last being λ. -/
structure Cuts (m : ℕ) where
  pos : 0 < m
  κ : Fin m → Cardinal.{u}
  strict : StrictMono κ
  inaccessible : ∀ c, (κ c).IsInaccessible

namespace Cuts
variable {m : ℕ} (D : Cuts.{u} m)

def last : Fin m := ⟨m - 1, Nat.sub_lt D.pos Nat.one_pos⟩
abbrev Letter := Iio (D.κ D.last).ord

theorem upper_le (c : Fin m) : (D.κ c).ord ≤ (D.κ D.last).ord := by
  apply Cardinal.ord_le_ord.mpr
  apply D.strict.monotone
  change c.val ≤ m - 1
  omega

/-- Zero or the previous cut, with the cut itself in the new interval. -/
def lower (c : Fin m) : Ordinal.{u} :=
  if h : c.val = 0 then 0 else (D.κ ⟨c.val - 1, by omega⟩).ord

theorem lower_lt (c : Fin m) : D.lower c < (D.κ c).ord := by
  unfold lower
  split
  · exact (D.inaccessible c).isRegular.ord_pos
  · exact Cardinal.ord_lt_ord.mpr (D.strict (Fin.mk_lt_mk.mpr (by omega)))

theorem separated {b c : Fin m} (h : b < c) : (D.κ b).ord ≤ D.lower c := by
  unfold lower
  split
  · omega
  · exact Cardinal.ord_le_ord.mpr (D.strict.monotone (Fin.le_def.mpr (by simp; omega)))

def base (c : Fin m) : D.Letter := ⟨D.lower c, (D.lower_lt c).trans_le (D.upper_le c)⟩

def color (x : D.Letter) : Fin m :=
  (Finset.univ.filter fun c => x.val < (D.κ c).ord).min'
    ⟨D.last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩

theorem below (x : D.Letter) : x.val < (D.κ (D.color x)).ord :=
  (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun c => x.val < (D.κ c).ord)
    ⟨D.last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩)).2

theorem color_le_iff (x : D.Letter) (c : Fin m) :
    D.color x ≤ c ↔ x.val < (D.κ c).ord :=
  ⟨fun h => (D.below x).trans_le (Cardinal.ord_le_ord.mpr (D.strict.monotone h)),
    fun h => Finset.min'_le (Finset.univ.filter fun b => x.val < (D.κ b).ord) c
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩

theorem least (x : D.Letter) : D.lower (D.color x) ≤ x.val := by
  unfold lower
  split
  · exact zero_le
  · by_contra! h
    have := (D.color_le_iff x _).mpr h
    change (D.color x).val ≤ (D.color x).val - 1 at this
    omega

theorem color_eq_iff (x : D.Letter) (c : Fin m) :
    D.color x = c ↔ D.lower c ≤ x.val ∧ x.val < (D.κ c).ord := by
  constructor
  · rintro rfl
    exact ⟨D.least x, D.below x⟩
  · rintro ⟨lo,hi⟩
    exact le_antisymm ((D.color_le_iff x c).mpr hi) (le_of_not_gt fun h =>
      (D.below x).not_ge ((D.separated h).trans lo))

def layout : Layout D.Letter m where
  color := D.color
  mono _ y h := (D.color_le_iff _ _).mpr (lt_of_le_of_lt h (D.below y))
  base := D.base
  tag c := (D.color_eq_iff _ _).mpr ⟨le_rfl, D.lower_lt c⟩
  least := D.least

theorem sizes : Sizes D.Letter := sizes_Iio (D.inaccessible D.last)

end Cuts
end
end Cardinals.GreedyWords
