module
public import Replay.PAConservative

@[expose] public section

/-! Bounds for numerical addresses in arbitrary binary arithmetic hosts.
A marked address is strictly smaller than the marking word. The proof
uses induction on the position, with a universal quantifier over words. -/
set_option autoImplicit false
namespace Replay.Host.Diagonal

variable {X : Type} [LinearOrder X] {R : Probe X} {B : Binary R}
  (h : R.Laws) (ind : Arith.Scheme B)

include h ind

theorem add_base (x : X) : R.ops.plus R.ops.base x = x :=
  PA.Algebra.zero_add (PA.reduct h ind).1 (PA.reduct h ind).2 x

theorem add_next (x y : X) : R.ops.plus (R.ops.next x) y = R.ops.next (R.ops.plus x y) :=
  PA.Algebra.next_add (PA.reduct h ind).1 (PA.reduct h ind).2 x y

theorem next_le {x y : X} : R.ops.next x ≤ R.ops.next y ↔ x ≤ y :=
  ((PA.reduct h ind).1.next_le _ _).trans (Binary.below_next h)

theorem add_mono (x : X) {y z : X} (e : y ≤ z) : R.ops.plus x y ≤ R.ops.plus x z := by
  obtain ⟨b,s⟩ := PA.reduct h ind
  rw [PA.Algebra.add_comm b s x,PA.Algebra.add_comm b s x]
  exact (show StrictMono (fun t => R.ops.plus t x) from
    fun _ _ lt => PA.Algebra.add_lt b s lt x).monotone e

private theorem le_plus_left (x y : X) : x ≤ R.ops.plus x y :=
  (h.basic.add_zero x).symm.le.trans (add_mono h ind x (h.basic.least y))

private theorem le_plus_right (x y : X) : y ≤ R.ops.plus x y := by
  rw [PA.Algebra.add_comm (PA.reduct h ind).1 (PA.reduct h ind).2 x y]
  exact le_plus_left h ind y x

private theorem le_square (x : X) : x ≤ R.ops.times x x := by
  by_cases e : x = R.ops.base
  · rw [e]
    exact h.basic.least _
  obtain ⟨y,rfl⟩ := h.basic.pred x e
  exact (le_plus_right h ind _ _).trans (h.basic.mul_next _ _).symm.le

theorem left_le (x y : X) : x ≤ R.pair x y :=
  le_plus_right h ind _ x

theorem right_le (x y : X) : y ≤ R.pair x y :=
  (le_plus_right h ind x y).trans ((le_square h ind _).trans (le_plus_left h ind _ x))

variable [Countable X]

theorem digit_lt {w i : X} (hi : R.digit w i = true) : i < w := by
  let p := fun t => ∀ u, R.digit u t = true → t < u
  have hp : B.Form p := .all (p := fun u t => R.digit u t = true → t < u)
    (.imp (.bit true .top (.lift .input)) (.lt (.lift .input) .top))
  refine ind.induction p hp ?_ ?_ i w hi
  · intro u hu
    obtain ⟨b,x,rfl⟩ := Binary.Low.split ind.induction h u
    rw [Binary.Low.head h] at hu
    subst b
    exact lt_of_le_of_lt (h.basic.least _) (Binary.current h _)
  · intro t ih u hu
    obtain ⟨b,x,rfl⟩ := Binary.Low.split ind.induction h u
    rw [Binary.Low.tail h] at hu
    have lt := ih x hu
    have pos := lt_of_le_of_lt (h.basic.least t) lt
    have step : R.ops.next x ≤ Binary.Low.dbl R x := by
      have first : R.ops.plus x (R.ops.next R.ops.base) = R.ops.next x :=
        (h.basic.add_next _ _).trans (congrArg R.ops.next (h.basic.add_zero _))
      exact first.symm.le.trans (add_mono h ind x ((h.basic.next_le _ _).mpr pos))
    have gap : x < Binary.Low.dbl R x := (h.basic.next_le _ _).mp step
    have low : Binary.Low.dbl R x ≤ Binary.Low.prepend R b x := by
      cases b
      · exact le_rfl
      · exact (Binary.current h _).le
    exact lt_of_le_of_lt ((h.basic.next_le _ _).mpr lt) (lt_of_lt_of_le gap low)

end Replay.Host.Diagonal
