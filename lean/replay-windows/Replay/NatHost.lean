module
public import Replay.ClockTable

@[expose] public section

/-! Interpretation of the host arithmetic in the standard natural numbers.
The time bound on decoding includes the current bit. Policy addresses
consist of a leading marker followed by the observed low bits. -/
set_option autoImplicit false
namespace Replay.Host
open Product.Family
noncomputable section

def standardDec (w t : ℕ) : ℕ := by
  classical
  exact if h : ∃ i, i ≤ t ∧ w.testBit i = true then Nat.find h else 0

def standard : Probe ℕ := ⟨natOps, fun x => 2^x, Nat.testBit, standardDec⟩

def standardKey (w k : ℕ) : ℕ := 2^k + w % 2^k

theorem standardKey_range (w k : ℕ) :
    2^k ≤ standardKey w k ∧ standardKey w k < 2^(k+1) := by
  have := Nat.mod_lt w (Nat.pow_pos (n := k) (by decide : 0 < 2))
  rw [standardKey, Nat.pow_succ]
  omega

theorem standardKey_low (w k j : ℕ) (hj : j < k) :
    (standardKey w k).testBit j = w.testBit j := by
  rw [standardKey, Nat.testBit_two_pow_add_gt hj]
  simp [Nat.testBit_mod_two_pow, hj]

def standardBinary : Binary standard where
  key := standardKey
  zero := Nat.zero_testBit
  single := by
    intro i j
    change (2^i : ℕ).testBit j = true ↔ j = i
    simp [Nat.testBit_two_pow, eq_comm]
  range := standardKey_range
  low := standardKey_low
  unique := by
    intro w k r h₁ h₂ he
    exact same_binary ⟨h₁,h₂⟩ (standardKey_range w k) fun j hj =>
      (he j hj).trans (standardKey_low w k j hj).symm
  write := by
    intro w i b
    cases b with
    | false =>
      refine ⟨w % 2^i, Nat.testBit_lt_two_pow (Nat.mod_lt _ (Nat.pow_pos (by decide))), ?_⟩
      intro j hj
      simp [standard, Nat.testBit_mod_two_pow, hj]
    | true =>
      refine ⟨standardKey w i, ?_, standardKey_low w i⟩
      change (standardKey w i).testBit i = true
      simp [standardKey, Nat.testBit_two_pow_add_eq, Nat.testBit_mod_two_pow]
  decode := by
    intro w t h
    have hn : ¬ ∃ i, i ≤ t ∧ w.testBit i = true := by
      rintro ⟨i, hi, hb⟩
      exact Bool.false_ne_true ((h i hi).symm.trans hb)
    change standardDec w t = 0
    rw [standardDec, dite_eq_right hn]
  first := by
    intro w t i hi hb hp
    have he : ∃ j, j ≤ t ∧ w.testBit j = true := ⟨i, hi, hb⟩
    change standardDec w t = i
    rw [standardDec, dite_eq_left he]
    refine le_antisymm (Nat.find_min' he ⟨hi, hb⟩) (le_of_not_gt fun h => ?_)
    exact Bool.false_ne_true ((hp _ h).symm.trans (Nat.find_spec he).2)

theorem standardInduction : standardBinary.Induction := by
  intro p _ h₀ hs
  exact Nat.rec (motive := p) h₀ hs

private theorem sum_pow_bound (x y : ℕ) : x+y ≤ 2^(max x y) := by
  cases h : max x y with
  | zero => omega
  | succ m =>
    have := Nat.lt_two_pow_self (n := m)
    rw [Nat.pow_succ]
    omega

theorem standardLaws : standard.Laws where
  basic := {
    succ_ne_zero := Nat.succ_ne_zero
    succ_inj := Nat.succ_injective
    pred := by
      intro x hx
      obtain ⟨y, hy⟩ := Nat.exists_eq_succ_of_ne_zero hx
      exact ⟨y, hy.symm⟩
    add_zero := Nat.add_zero
    add_next := Nat.add_succ
    mul_zero := Nat.mul_zero
    mul_next := Nat.mul_succ
    least := Nat.zero_le
    next_le := fun _ _ => Iff.rfl
    exp_zero := rfl
    exp_next := by
      intro x
      change 2^(x+1) = 2^x + 2^x
      rw [Nat.pow_succ, Nat.mul_two]
    parity := by
      intro x
      change (x+x).testBit 0 = false ∧ (x+x+1).testBit 0 = true
      rw [← Nat.mod_two_eq_zero_iff_testBit_zero, ← Nat.mod_two_eq_one_iff_testBit_zero]
      omega
    shift := by
      intro x i
      change (x+x).testBit (i+1) = x.testBit i ∧ (x+x+1).testBit (i+1) = x.testBit i
      rw [Nat.testBit_add_one, Nat.testBit_add_one, show (x+x)/2 = x by omega,
        show (x+x+1)/2 = x by omega]
      exact ⟨rfl, rfl⟩ }
  mono := fun _ _ h => Nat.pow_le_pow_right (by decide : 0 < 2) h
  plusBound := fun x y => (sum_pow_bound x y).trans Nat.lt_two_pow_self.le
  timesBound := by
    intro x y
    calc
      x*y ≤ 2^x * 2^y := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
      _ = 2^(x+y) := (Nat.pow_add _ _ _).symm
      _ ≤ 2^(2^(max x y)) := Nat.pow_le_pow_right (by decide) (sum_pow_bound x y)

end
end Replay.Host
