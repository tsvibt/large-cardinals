module

public import Cardinals.Triples.Basic

/-! Ordinary rows on closed domains. See finiteness-in-PA.md Part A §§3–5.
The path proof needs only weak monotonicity and the two tests for killing a vertex. -/
@[expose] public section
namespace Cardinals.ExpressionColors

open Triples

/-- (H1)–(H3), with the induced preorder packaged in the existing table type. -/
structure Ranked (α : Type) (s : Nat) extends Table α 3 where
  level : α → Nat
  bound : ∀ x, level x ≤ s
  top : ∀ x, level x = s ↔ x = e
  test : ∀ x y, op x (op x (op x y)) = e ↔ level x ≤ level y

namespace Ranked
variable {α : Type} {s : Nat} (A : Ranked α s)

theorem mono (p : α) {x y : α} (h : A.level x ≤ A.level y) :
    A.level (A.op p x) ≤ A.level (A.op p y) := by
  apply (A.test _ _).mp
  rw [← A.ld, ← A.ld, ← A.ld, (A.test x y).mpr h, A.zero_right]

theorem killed {p x : α} (h : A.op p x = A.e) : A.level p ≤ A.level x := by
  apply (A.test _ _).mp
  rw [h, A.zero_right, A.zero_right]

/-- If the row does not raise the input level, neither can its cube. -/
theorem kill_of_le {p x : α} (h : A.level p ≤ A.level x)
    (h' : A.level (A.op p x) ≤ A.level x) : x = A.e := by
  have h₂ := Nat.le_trans (A.mono p h') h'
  have h₃ := Nat.le_trans (A.mono p h₂) h'
  rw [(A.test p x).mpr h, (A.top _).mpr rfl] at h₃
  exact (A.top x).mp (Nat.le_antisymm (A.bound x) h₃)

structure Domain where
  mem : α → Prop
  unit : mem A.e
  mul : ∀ {x y}, mem x → mem y → mem (A.op x y)

namespace Domain
variable {A} (D : A.Domain)

def project (p : α) : A.Domain where
  mem z := ∃ y, D.mem y ∧ A.op p y = z
  unit := ⟨_, D.unit, A.zero_right p⟩
  mul := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, D.mul hx hy, A.ld p x y⟩

def Highest (x : α) : Prop :=
  D.mem x ∧ x ≠ A.e ∧ ∀ y, D.mem y → y ≠ A.e → A.level y ≤ A.level x

theorem kill_highest {x p : α} (hx : D.Highest x) (hp : D.mem p) (hne : p ≠ A.e) :
    A.op p x = A.e := by
  by_contra h
  exact hx.2.1 (A.kill_of_le (hx.2.2 p hp hne) (hx.2.2 _ (D.mul hp hx.1) h))

theorem highest_of_killed {p x : α} (hp : D.Highest p) (hx : D.mem x) (hne : x ≠ A.e)
    (h : A.op p x = A.e) : D.Highest x :=
  ⟨hx, hne, fun y hy hn => Nat.le_trans (hp.2.2 y hy hn) (A.killed h)⟩

end Domain
end Ranked
end Cardinals.ExpressionColors
