module

public import Cardinals.ExpressionColors.Terms

/-! Part A §3, steps 1–5. No product on the palette is postulated. -/
@[expose] public section
namespace Cardinals.ExpressionColors.Rules

open Term
variable {ι : Type} {s : Nat} {h : Term ι → Nat} (R : Rules s h)
include R

theorem top_e : h .e = s := by
  have p := (R.test .e .e).mpr (Nat.le_refl _)
  unfold Term.cube at p
  rw [(R.unit _).color, (R.unit _).color, (R.unit _).color] at p
  exact p

theorem distribute (z x y : Term ι) :
    Same h (z.mul (x.cube y)) ((z.mul x).cube (z.mul y)) := by
  have refl (a) : Same h a a := fun _ => rfl
  intro C
  exact (R.ld z x _ C).trans (((refl _).mul (R.ld z x _)) C |>.trans
    (((refl _).mul ((refl _).mul (R.ld z x y))) C))

theorem strict {t x y : Term ι} (ht : h t = s) (lt : h x < h y) :
    h (t.mul x) < h (t.mul y) := by
  apply Nat.lt_of_not_ge
  intro le
  have p := (R.distribute t y x).color.trans ((R.test _ _).mpr le)
  have q := (R.test t (y.cube x)).mp (R.closed t _ (R.closed t _ p))
  rw [ht] at q
  exact Nat.not_le_of_gt lt ((R.test y x).mp (Nat.le_antisymm (R.bound _) q))

/-- Strict increase along an orbit would exhaust the palette in one
direction, strict decrease in the other. -/
theorem erase_color {t : Term ι} (ht : h t = s) (x : Term ι) : h (t.mul x) = h x := by
  have orbit (n : Nat) (y : Term ι) :
      (h y < h (t.mul y) → h y + n ≤ s) ∧ (h (t.mul y) < h y → n ≤ h y) := by
    induction n generalizing y with
    | zero => exact ⟨fun _ => R.bound _, fun _ => Nat.zero_le _⟩
    | succ n ih =>
      constructor
      · intro lt
        have := (ih (t.mul y)).1 (R.strict ht lt)
        omega
      · intro lt
        have := (ih (t.mul y)).2 (R.strict ht lt)
        omega
  have := orbit (s+1) x
  have := R.bound x
  omega

theorem erase_context (C : Ctx ι) {t : Term ι} (ht : h t = s) (x : Term ι) :
    h (C.fill (t.mul x)) = h (C.fill x) := by
  induction C generalizing t x with
  | hole => exact R.erase_color ht x
  | right C y ih => exact (R.ld y t x C).trans (ih (R.closed y t ht) (y.mul x))
  | left C y ih =>
    exact (ih (R.closed (t.mul x) t ht) ((t.mul x).mul y)).symm.trans
      (((R.ld (t.mul x) t y C).symm.trans (R.ld t x y C).symm).trans (ih ht (x.mul y)))

theorem top_same {t u : Term ι} (ht : h t = s) (hu : h u = s) : Same h t u := by
  intro C
  induction C generalizing t u with
  | hole => exact ht.trans hu.symm
  | right C y ih => exact ih (R.closed y _ ht) (R.closed y _ hu)
  | left C y _ => exact (R.erase_context C ht y).trans (R.erase_context C hu y).symm

end Cardinals.ExpressionColors.Rules
