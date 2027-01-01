module
public import Replay.HostBudget
public import Replay.Peano
public import Replay.HostRestriction

@[expose] public section

/-! The host clock table, using number codes for words and strategies.
At times j ≥ m compare A's bit m with the test i ≤ j on the unsigned
value i of B's first m bits. This is a causal label. Only a formula in
the binary language is used for the least-failure argument. -/
set_option autoImplicit false
namespace Replay.Host
open Lower
variable {X P : Type} [LinearOrder X] {R : Probe X} {N : X} {L : Launch P X X}

/-- The ordinary numerical budget in this host. -/
def Probe.Laws.fuel (h : R.Laws) : Fuel X where
  base := R.ops.base
  next := R.ops.next
  least := h.basic.least
  step := h.basic.next_le
  prev x hx := h.basic.pred x (ne_of_gt hx)

namespace Binary
variable (B : Binary R)

/-- Little-endian value on a finite prefix. Both the bound and the
comparison of bits use host positions. -/
def LowValue (R : Probe X) (m : X) (y : X → Bool) (i : X) : Prop :=
  i < R.exp m ∧ ∀ j, j < m → R.digit i j = y j

/-- This describes only the output rule of the clock. The low-value
relation is required to be total on the histories that occur here.
No least failure or pair of successful plays is part of the rule. -/
def ClockTable (L : Launch P X X) (N : X) : Prop :=
  ∀ m, m < N → ∃ p, ∀ a w,
    let b := R.digit a R.ops.base
    let x := if b then B.move true a w else R.digit w
    let y := if b then R.digit w else B.move false a w
    (L p a w).side = b ∧ (∃ i, LowValue R m y i) ∧
      ∀ i, LowValue R m y i → ∀ zs j, m ≤ j → j < N →
        (R.digit ((L p a w).out zs) j = true ↔ (x m = true ↔ i ≤ j))

theorem first_wrong (h : R.Laws) (ind : B.Induction) (a m i : X)
    (hi : B.move true a i m ≠ true) :
    ∃ l, l ≤ i ∧ B.move true a l m ≠ true ∧ ∀ v, v < l → B.move true a v m = true := by
  by_contra hn
  let Good := fun t => ∀ v, v < t → B.move true a v m = true
  have frm : B.Form Good := by
    apply Form.all (p := fun v t => v < t → B.move true a v m = true)
    exact .imp (.lt .top (.lift .input)) (.bit true (.const a) (.key .top (.const m)))
  have h0 : Good R.ops.base := fun v hv => (not_lt_of_ge (h.basic.least v) hv).elim
  have hs (t) (ht : Good t) : Good (R.ops.next t) := by
    intro v hv
    have vle : v ≤ t := le_of_not_gt fun htv => not_le_of_gt hv ((h.basic.next_le _ _).mpr htv)
    rcases lt_or_eq_of_le vle with lt|rfl
    · exact ht _ lt
    by_cases le : v ≤ i
    · by_contra bad
      exact hn ⟨v,le,bad,ht⟩
    · exact (hi (ht _ (lt_of_not_ge le))).elim
  exact hi (ind Good frm h0 hs _ _ ((h.basic.next_le _ _).mp le_rfl))

theorem reply_prefix (h : R.Laws) (a m : X) (j : X) (hj : j < m) :
    B.move false a R.ops.base j = B.move false a (R.exp m) j := by
  apply congrArg (R.digit a)
  apply B.unique _ _ _ (B.range _ _).1 (B.range _ _).2
  intro l hl
  have lm := lt_of_lt_of_le hl ((h.basic.next_le _ _).mpr hj)
  rw [B.low _ _ _ hl,B.zero]
  exact (Bool.eq_false_iff.mpr fun he => ne_of_lt lm ((B.single _ _).mp he)).symm


/-- For B use zero and the singleton at m. Their B replies agree below
m, so both plays use the same comparison and exactly one public A input
agrees with it. For A choose the challenger word to be the address itself. -/
theorem hasClock (h : R.Laws) (ind : B.Induction) (clock : B.ClockTable L N) :
    HasClock L R.digit R.exp N := by
  intro m hm
  obtain ⟨p,hp⟩ := clock m hm
  refine ⟨p,fun a => ?_⟩
  cases b : R.digit a R.ops.base with
  | false =>
    have h0 := hp a R.ops.base
    have h1 := hp a (R.exp m)
    simp only [b,Bool.false_eq_true,↓reduceIte] at h0 h1
    refine Or.inl ⟨_,_,h0.1,h1.1,?_⟩
    obtain ⟨i,hi⟩ := h0.2.1
    have hs : LowValue R m (B.move false a (R.exp m)) i :=
      ⟨hi.1,fun j hj => (hi.2 j hj).trans (B.reply_prefix h a m j hj)⟩
    intro xs ys j h₁ h₂
    rw [h0.2.2 _ hi xs _ h₁ h₂,h1.2.2 _ hs ys _ h₁ h₂,B.zero,B.single]
    by_cases e : i ≤ j <;> simp [e]
  | true =>
    refine Or.inr ⟨id,fun i => B.move true a i m,?_,fun i _ => B.first_wrong h ind a m i⟩
    intro i hi
    have h' := hp a i
    simp only [b,↓reduceIte] at h'
    exact ⟨h'.1,h'.2.2 i ⟨hi,fun _ _ => rfl⟩⟩

include B in
theorem exp_strict (h : R.Laws) : StrictMono R.exp := by
  intro x y hxy
  have p := B.range R.ops.base x
  exact lt_of_lt_of_le (lt_of_le_of_lt p.1 p.2) (h.mono ((h.basic.next_le _ _).mpr hxy))

theorem internalWin (h : R.Laws) (ind : B.Induction) (clock : B.ClockTable L N)
    {K : X} (big : h.fuel.Large K)
    (win : Verdict X X) (step : Unfolds L R.digit N h.fuel win) (initial : win K (start K)) :
    InternalWin L R.digit R.exp N K :=
  ⟨h.fuel,win,big,B.exp_strict h,B.hasClock h ind clock,step,initial⟩

end Binary
end Replay.Host
