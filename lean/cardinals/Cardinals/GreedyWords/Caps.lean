module

public import Cardinals.GreedyWords.Rigidity

/-! Given one bad height q(x) per candidate critical point, attach to x
a rigid ordinal above that height which is unchanged throughout [x,q(x)]. -/

@[expose] public section
namespace Cardinals.GreedyWords
noncomputable section
open Set Order Cardinal Ordinal Rigidity
universe u

abbrev Index (κ : Cardinal.{u}) := Iio κ.ord

structure Caps {κ : Cardinal.{u}} (q : Index κ → Index κ) where
  cap : Index κ → Ordinal.{u}
  mono : Monotone cap
  above : ∀ x, (q x).val < cap x
  small : ∀ x, cap x < κ.ord
  same : ∀ x y, x ≤ y → y ≤ q x → cap y = cap x
  ops : ∀ γ : Ordinal.{u}, ℕ → Iio γ → Iio γ
  rigid : ∀ x, Rigid (ops (cap x))

namespace Caps
variable {κ : Cardinal.{u}} {q : Index κ → Index κ}

theorem exists_caps (hk : κ.IsInaccessible) (q : Index κ → Index κ) :
    Nonempty (Caps q) := by
  let := hk.isRegular.isRegularCardinalOrder_Iio
  have : Nonempty (Index κ) := ⟨⟨0,hk.isRegular.ord_pos⟩⟩
  have h : ℵ₀ < cof (Index κ) := by
    rw [cof_eq_cardinalMk, cardinalMk_Iio, card_ord, Cardinal.aleph0_lt_lift]
    exact hk.aleph0_lt
  have := (noTopOrder_iff_noMaxOrder _).mp (one_lt_cof_iff.mp (one_lt_aleph0.trans h))
  let C : Set (Index κ) := {x | ∀ y < x, q y < x}
  have club : IsClub C :=
    IsClub.diag (f := fun y => Ioi (q y)) h.ne' fun _ => isClub_Ioi _
  have step (x : Index κ) : ∃ z ∈ C ∩ Ioi x, ∀ y ∈ C ∩ Ioi x, ¬y < z :=
    wellFounded_lt.has_min _ (club.inter_Ioi x).nonempty
  choose z hz least using step
  have mono : Monotone z := fun _ _ xy =>
    le_of_not_gt (least _ _ ⟨(hz _).1,xy.trans_lt (hz _).2⟩)
  have high (x) : q x < z x := (hz x).1 x (hz x).2
  let b (x : Index κ) := max ℵ₀ (z x).val.card
  let c (x : Index κ) := (succ (b x)).ord
  have big (x) : (z x).val < c x := Cardinal.lt_ord.mpr (Order.lt_succ_iff.mpr (le_max_right _ _))
  classical
  let r (γ : Ordinal.{u}) :=
    if ex : ∃ f : ℕ → Iio γ → Iio γ, Rigid f then ex.choose else fun _ => id
  refine ⟨⟨c,?_,fun x => lt_trans (high x) (big x),?_,?_,r,?_⟩⟩
  · intro x y xy
    exact Cardinal.ord_le_ord.mpr (Order.succ_le_succ
      (max_le_max le_rfl (Ordinal.card_le_card (mono xy))))
  · intro x
    exact Cardinal.ord_lt_ord.mpr (hk.isSuccLimit.succ_lt
      (max_lt hk.aleph0_lt (Cardinal.lt_ord.mp (z x).property)))
  · intro x y xy yq
    have eq := le_antisymm (le_of_not_gt (least y (z x)
      ⟨(hz x).1, yq.trans_lt (high x)⟩)) (mono xy)
    unfold c b
    rw [eq]
  · intro x
    have ex : ∃ f : ℕ → Iio (c x) → Iio (c x), Rigid f :=
      Rigidity.successor (le_max_left _ _)
    unfold r
    rw [dite_eq_left ex]
    exact ex.choose_spec

variable (D : Caps q)

def height (i : Index κ) := D.cap i + i.val

theorem height_lt (hk : κ.IsInaccessible) (i : Index κ) : D.height i < κ.ord := by
  rw [height, Cardinal.lt_ord, card_add]
  exact Cardinal.add_lt_of_lt hk.aleph0_lt.le (Cardinal.lt_ord.mp (D.small i))
    (Cardinal.lt_ord.mp i.property)

theorem le_height (i : Index κ) : D.cap i ≤ D.height i := le_self_add

theorem strict : StrictMono D.height := by
  intro x y xy
  unfold height
  exact (add_lt_add_right (show x.val < y.val from xy) _).trans_le
    (add_le_add_left (D.mono xy.le) _)

end Caps
end
end Cardinals.GreedyWords
