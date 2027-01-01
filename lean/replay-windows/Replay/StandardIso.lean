module
public import Replay.Unfold
public import Replay.NatHost

@[expose] public section

/-! If no host element dominates all external numerals, the numeral
map is an order isomorphism. Its compatibility with binary arithmetic
is forced by the recursion equations and the uniqueness of prefix keys. -/
set_option autoImplicit false
namespace Replay.Host
open Product.Family
variable {X : Type} [LinearOrder X] {R : Probe X} {B : Binary R}

structure StandardIso (B : Binary R) where
  e : ℕ ≃o X
  base : e 0 = R.ops.base
  next : ∀ i, e (i+1) = R.ops.next (e i)
  plus : ∀ i j, e (i+j) = R.ops.plus (e i) (e j)
  times : ∀ i j, e (i*j) = R.ops.times (e i) (e j)
  exp : ∀ i, e (2^i) = R.exp (e i)
  digit : ∀ w i, R.digit (e w) (e i) = w.testBit i
  key : ∀ w i, B.key (e w) (e i) = e (2^i + w % 2^i)
  dec : ∀ w t, R.dec (e w) (e t) = e (standardDec w t)

def StandardIso.initial (f : StandardIso B) : InitialMap natOps R.ops where
  embed := f.e
  inj := f.e.injective
  order _ _ := f.e.le_iff_le
  down y _ _ := f.e.surjective y
  base := f.base
  next := f.next
  plus := f.plus
  times := f.times

namespace Fuel
variable (f : Fuel X)

theorem numeral_strict : StrictMono f.numeral :=
  strictMono_nat_of_lt_succ fun n => (f.step (f.numeral n) _).mp le_rfl

/-- In every host the standard numerals form an initial segment. -/
theorem numeral_down {x : X} {n : ℕ} (hx : x ≤ f.numeral n) :
    ∃ m, f.numeral m = x := by
  induction n with
  | zero => exact ⟨0, le_antisymm (f.least x) hx⟩
  | succ n ih =>
    rcases hx.eq_or_lt with he|hl
    · exact ⟨_,he.symm⟩
    exact ih (le_of_not_gt fun h => not_le_of_gt hl ((f.step _ _).mpr h))

theorem numeral_onto (hstd : ¬ ∃ k, f.Large k) : Function.Surjective f.numeral := by
  intro x
  by_contra hn
  exact hstd ⟨x,fun _ => lt_of_not_ge fun h => hn (f.numeral_down h)⟩

noncomputable def numeralIso (hstd : ¬ ∃ k, f.Large k) : ℕ ≃o X :=
  StrictMono.orderIsoOfSurjective f.numeral f.numeral_strict (f.numeral_onto hstd)

end Fuel

namespace Probe.Laws
variable (h : R.Laws)

/-- These equations also apply to the standard part of a nonstandard host. -/
theorem numeral_next (i : ℕ) : h.fuel.numeral (i+1) = R.ops.next (h.fuel.numeral i) := rfl

theorem numeral_plus (i j : ℕ) :
    h.fuel.numeral (i+j) = R.ops.plus (h.fuel.numeral i) (h.fuel.numeral j) := by
  induction j with
  | zero => exact (h.basic.add_zero _).symm
  | succ j ih =>
    rw [Nat.add_succ,Fuel.numeral,ih]
    exact (h.basic.add_next _ _).symm

theorem numeral_times (i j : ℕ) :
    h.fuel.numeral (i*j) = R.ops.times (h.fuel.numeral i) (h.fuel.numeral j) := by
  induction j with
  | zero => exact (h.basic.mul_zero _).symm
  | succ j ih =>
    rw [Nat.mul_succ,h.numeral_plus,ih]
    exact (h.basic.mul_next _ _).symm

/-- Transfer of bounded formulas along the numeral map is available
even when the host has elements above the standard part. -/
def numeralInitial (h : R.Laws) : InitialMap natOps R.ops where
  embed := h.fuel.numeral
  inj := h.fuel.numeral_strict.injective
  order _ _ := h.fuel.numeral_strict.le_iff_le
  down _ _ := h.fuel.numeral_down
  base := rfl
  next := h.numeral_next
  plus := h.numeral_plus
  times := h.numeral_times

theorem numeral_exp (i : ℕ) : h.fuel.numeral (2^i) = R.exp (h.fuel.numeral i) := by
  induction i with
  | zero => exact h.basic.exp_zero.symm
  | succ i ih =>
    rw [Nat.pow_succ,Nat.mul_two,h.numeral_plus,ih]
    exact (h.basic.exp_next _).symm

theorem numeral_digit (w i : ℕ) :
    R.digit (h.fuel.numeral w) (h.fuel.numeral i) = w.testBit i := by
  induction i generalizing w with
  | zero =>
    obtain ⟨x,hx⟩ : ∃ x : ℕ, w = x+x ∨ w = (x+x)+1 := ⟨w/2,by omega⟩
    rcases hx with rfl|rfl
    · rw [h.numeral_plus, Nat.mod_two_eq_zero_iff_testBit_zero.mp (show (x+x)%2 = 0 by omega)]
      exact (h.basic.parity _).1
    · rw [h.numeral_next (x+x),h.numeral_plus x x,
        Nat.mod_two_eq_one_iff_testBit_zero.mp (show (x+x+1)%2 = 1 by omega)]
      exact (h.basic.parity _).2
  | succ i ih =>
    obtain ⟨x,hx⟩ : ∃ x : ℕ, w = x+x ∨ w = (x+x)+1 := ⟨w/2,by omega⟩
    rw [Nat.testBit_succ]
    rcases hx with rfl|rfl
    · rw [h.numeral_plus, show (x+x)/2 = x by omega, ← ih]
      exact (h.basic.shift _ _).1
    · rw [h.numeral_next (x+x),h.numeral_plus x x,show (x+x+1)/2 = x by omega, ← ih]
      exact (h.basic.shift _ _).2

theorem numeral_key (B : Binary R) (w i : ℕ) :
    B.key (h.fuel.numeral w) (h.fuel.numeral i) = h.fuel.numeral (standardKey w i) := by
  symm
  apply B.unique
  · rw [← h.numeral_exp]
    exact h.fuel.numeral_strict.monotone (standardKey_range w i).1
  · exact (h.fuel.numeral_strict (standardKey_range w i).2).trans_eq (h.numeral_exp (i+1))
  · intro x hx
    obtain ⟨j,rfl⟩ := h.fuel.numeral_down hx.le
    rw [h.numeral_digit,h.numeral_digit,standardKey_low _ _ _ (h.fuel.numeral_strict.lt_iff_lt.mp hx)]

theorem numeral_dec (B : Binary R) (w t : ℕ) :
    R.dec (h.fuel.numeral w) (h.fuel.numeral t) = h.fuel.numeral (standardDec w t) := by
  classical
  rw [standardDec]
  split
  · rename_i he
    obtain ⟨hle,hb⟩ := Nat.find_spec he
    apply B.first _ _ _ (h.fuel.numeral_strict.monotone hle) ((h.numeral_digit _ _).trans hb)
    intro x hx
    obtain ⟨j,rfl⟩ := h.fuel.numeral_down hx.le
    have hj := h.fuel.numeral_strict.lt_iff_lt.mp hx
    rw [h.numeral_digit]
    exact Bool.eq_false_iff.mpr fun ht => Nat.find_min he hj ⟨hj.le.trans hle,ht⟩
  · rename_i he
    apply B.decode
    intro x hx
    obtain ⟨j,rfl⟩ := h.fuel.numeral_down hx
    rw [h.numeral_digit]
    exact Bool.eq_false_iff.mpr fun ht => he ⟨j,h.fuel.numeral_strict.le_iff_le.mp hx,ht⟩

end Probe.Laws

noncomputable def Binary.standardIso (B : Binary R) (h : R.Laws)
    (hstd : ¬ ∃ k, h.fuel.Large k) : StandardIso B where
  e := h.fuel.numeralIso hstd
  base := rfl
  next _ := rfl
  plus := h.numeral_plus
  times := h.numeral_times
  exp := h.numeral_exp
  digit := h.numeral_digit
  key := h.numeral_key B
  dec := h.numeral_dec B

theorem Binary.standardIso_apply (B : Binary R) (h : R.Laws)
    (hstd : ¬ ∃ k, h.fuel.Large k) (i : ℕ) :
    (B.standardIso h hstd).e i = h.fuel.numeral i := rfl

end Replay.Host
