module

public import Cardinals.Deletion.Finite

/-! The table from increasing-lists/README.md, "A small sharp example". -/

@[expose] public section

namespace Cardinals.Deletion.Example

open Family

def ten : Family
  | 3 => [2]
  | 7 => [4, 5, 6]
  | 8 => [0, 5, 6]
  | 9 => [0, 1, 6]
  | 10 => [0, 1, 2]
  | y => List.range y

theorem valid : Valid ten 10 := by decide +kernel

theorem rounds (k : Nat) :
    (Survives ten 10 1 k ↔ k = 1 ∨ k = 3) ∧
    (Survives ten 10 2 k ↔ k = 1) ∧ ¬ Survives ten 10 3 k := by
  have table : ∀ i ≤ 10,
      (test ten 10 1 i ↔ i = 1 ∨ i = 3) ∧
      (test ten 10 2 i ↔ i = 1) ∧ ¬ test ten 10 3 i := by decide +kernel
  by_cases h : k ≤ 10
  · simpa only [test_iff] using table k h
  have no : ∀ r, ¬ Survives ten 10 r k := fun _ s => h (bounds ten s).2
  simp [no, show k ≠ 1 by omega, show k ≠ 3 by omega]

theorem twoRoots :
    ∃ J : System, J.Strong 2 ∧ Exactly 2 J.Root ∧
      (∀ x, J.point x → x ≤ 10) ∧ (∀ f, J.label f → f ≤ 10) := by
  obtain ⟨J, w, e, le⟩ := finiteReduction valid ((rounds 1).2.1.mpr rfl)
  have cnt : count 2 (depth ten 1) = 2 := by
    rw [depth_stop (show d ten 1 = 1 by rfl)]
    decide
  rw [cnt] at e
  obtain ⟨⟨laws, unique, _, supply⟩, small, named⟩ := w
  exact ⟨J, ⟨⟨laws, unique, e.many (Nat.le_refl _), supply⟩, small, named⟩, e, le⟩

end Cardinals.Deletion.Example
