module

public import Cardinals.ExpressionColors.Size

/-! Part A §6, the closed bound on the recursive estimate. -/
@[expose] public section
namespace Cardinals.ExpressionColors

private theorem geom {b : Nat} (hb : 2 ≤ b) (n : Nat) :
    (∑ j ∈ Finset.range n, b ^ j) + 1 ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.pow_succ]
    exact Nat.le_trans (by omega) (Nat.mul_le_mul_left (b ^ n) hb)

private theorem two_le_B {m : Nat} (hm : 1 ≤ m) (r : Nat) : 2 ≤ B (r+1) m := by
  rw [B]
  have pos (n : Nat) (hn : 0 < n) : 1 ≤ ∑ j ∈ Finset.range n, B r m ^ j := by
    cases n with
    | zero => omega
    | succ n =>
      rw [Finset.sum_range_succ']
      simp
  exact Nat.add_le_add_left (Nat.mul_le_mul hm (pos _ (Nat.pow_pos (by decide)))) 1

private theorem exponent (r : Nat) :
    1 + (2 ^ (r * (r+1) / 2) - 1) * 2 ^ (r+1) ≤
      2 ^ ((r+1) * (r+1+1) / 2) - 1 := by
  have tri : (r+1) * (r+1+1) / 2 = r * (r+1) / 2 + (r+1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
    omega
  rw [tri, Nat.pow_add 2 (r * (r+1) / 2) (r+1), Nat.sub_mul, Nat.one_mul]
  have h : 2 ≤ 2 ^ (r+1) := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ r+1 by omega)
  have h' : 2 ^ (r+1) ≤ 2 ^ (r * (r+1) / 2) * 2 ^ (r+1) :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  omega

theorem closed_bound (r m : Nat) : B r m ≤ (2*m+1) ^ (2 ^ (r * (r+1) / 2) - 1) := by
  by_cases zero : m = 0
  · subst m
    cases r <;> simp [B]
  have hm : 1 ≤ m := by omega
  induction r with
  | zero => simp [B]
  | succ r ih =>
    cases r with
    | zero =>
      change 1 + m * (∑ j ∈ Finset.range 2, 1 ^ j) ≤ (2*m+1) ^ 1
      simp [Nat.mul_two]
      omega
    | succ t =>
      let r := t + 1
      let b := B r m
      let a := 2*m+1
      let E := 2 ^ (r * (r+1) / 2) - 1
      let n := 2 ^ (r+1)
      have sum := Nat.mul_le_mul_left m (geom (two_le_B hm t) n)
      rw [Nat.mul_add, Nat.mul_one] at sum
      rw [B]
      calc
        1 + m * (∑ j ∈ Finset.range n, b ^ j) ≤ m * b ^ n := by
          rw [Nat.add_comm]
          exact Nat.le_trans (Nat.add_le_add_left hm _) sum
        _ ≤ a * (a ^ E) ^ n :=
          Nat.mul_le_mul (by unfold a; omega) (Nat.pow_le_pow_left ih _)
        _ = a ^ (1 + E * n) := by rw [Nat.pow_add, Nat.pow_one, Nat.pow_mul]
        _ ≤ _ := Nat.pow_le_pow_right (by unfold a; omega) (exponent r)

end Cardinals.ExpressionColors
