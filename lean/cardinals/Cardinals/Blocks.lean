module

public import Cardinals.Ineffability

/-! Adaptive finite blocks of list challenges, as in the Full-Domain Triples notes. -/
@[expose] public section

open Ordinal
namespace Cardinals
variable {α : Type*} [LinearOrder α]

/-- The first move of a nonempty round is answered before the remaining
challenges are known. At zero the continuation P is tested on the current set. -/
def Rounds (P : Set α → Prop) : ℕ → Set α → Prop
  | 0 => P
  | n + 1 => Thin (Rounds P n)

/-- The next length is chosen on the set surviving the preceding block. -/
def Blocks : ℕ → Set α → Prop
  | 0 => IsStationary
  | r + 1 => fun S => ∀ n, Rounds (Blocks r) n S

theorem rounds_eq (o : Ordinal) (n : ℕ) :
    (Rounds (Positive o) n : Set α → Prop) = Positive (o + n) := by
  induction n with
  | zero => simp [Rounds]
  | succ n ih =>
    rw [Rounds, ih, Nat.cast_succ, ← add_assoc]
    funext S
    exact propext Positive.successor.symm

theorem positive_add_omega (o : Ordinal) (S : Set α) :
    Positive (o + ω) S ↔ ∀ n : ℕ, Positive (o + n) S := by
  refine ⟨fun h n => h.lower (add_le_add_right (natCast_lt_omega0 n).le o), fun h => ?_⟩
  rw [Positive]
  refine ⟨(h 0).stationary, fun b hb => ?_⟩
  obtain ⟨a, ha, hba⟩ := (Ordinal.lt_add_iff omega0_ne_zero).mp hb
  obtain ⟨n, rfl⟩ := lt_omega0.mp ha
  apply Positive.successor.mp
  apply (h (n+1)).lower
  rw [Nat.cast_succ, ← add_assoc]
  exact add_le_add_left hba 1

universe v
theorem blocks_eq (r : ℕ) : (Blocks r : Set α → Prop) = Positive (ω * r : Ordinal.{v}) := by
  induction r with
  | zero => funext S; simp [Blocks]
  | succ r ih =>
    funext S
    simp only [Blocks, ih, rounds_eq, Nat.cast_succ, mul_add, mul_one, positive_add_omega]

end Cardinals
