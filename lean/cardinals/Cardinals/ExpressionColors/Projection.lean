module

public import Cardinals.ExpressionColors.Levels
public import Mathlib.Data.Finset.Max

/-! Part A §4 (L6–L7). Only the palette is assumed finite. -/
@[expose] public section
namespace Cardinals.ExpressionColors.Ranked.Domain

open scoped Classical

variable {α : Type} {s : Nat} {A : Ranked α s} (D : A.Domain)

noncomputable def levels : Finset Nat := by
  classical
  exact (Finset.range s).filter fun i => ∃ x, D.mem x ∧ x ≠ A.e ∧ A.level x = i

theorem mem_levels {i : Nat} :
    i ∈ D.levels ↔ ∃ x, D.mem x ∧ x ≠ A.e ∧ A.level x = i := by
  unfold levels
  rw [Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨x, _, hx, rfl⟩ := h
  exact Finset.mem_range.mpr (Nat.lt_of_le_of_ne (A.bound x) (mt (A.top x).mp hx))

theorem levels_bound : D.levels.card ≤ s := by
  unfold levels
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

theorem get_highest {y : α} (hy : D.mem y) (hne : y ≠ A.e) : ∃ x, D.Highest x := by
  have h : D.levels.Nonempty := ⟨_, D.mem_levels.mpr ⟨y, hy, hne, rfl⟩⟩
  obtain ⟨x, hx, hn, eq⟩ := D.mem_levels.mp (D.levels.max'_mem h)
  exact ⟨x, hx, hn, fun z hz nz => (D.levels.le_max' _ (D.mem_levels.mpr ⟨z, hz, nz, rfl⟩)).trans_eq eq.symm⟩

theorem drop {p : α} (hp : D.mem p) (hne : p ≠ A.e) :
    (D.project p).levels.card < D.levels.card := by
  classical
  obtain ⟨x, hx⟩ := D.get_highest hp hne
  let rep (i : Nat) := if h : ∃ z, A.level z = i then h.choose else A.e
  have spec (z : α) : A.level (rep (A.level z)) = A.level z := by
    have h : ∃ u, A.level u = A.level z := ⟨z, rfl⟩
    simp only [rep, dite_eq_left h]
    exact h.choose_spec
  let f (i : Nat) := A.level (A.op p (rep i))
  have sub : (D.project p).levels ⊆ (D.levels.erase (A.level x)).image f := by
    intro i hi
    obtain ⟨_, ⟨z, hz, rfl⟩, hn, rfl⟩ := (D.project p).mem_levels.mp hi
    have nz : z ≠ A.e := by
      rintro rfl
      exact hn (A.zero_right p)
    have ne : A.level z ≠ A.level x := by
      intro eq
      exact hn (D.kill_highest ⟨hz, nz, fun y hy ny => (hx.2.2 y hy ny).trans_eq eq.symm⟩ hp hne)
    exact Finset.mem_image.mpr ⟨_, Finset.mem_erase.mpr
      ⟨ne, D.mem_levels.mpr ⟨z, hz, nz, rfl⟩⟩,
      Nat.le_antisymm (A.mono p (spec z).le) (A.mono p (spec z).ge)⟩
  exact Nat.lt_of_le_of_lt ((Finset.card_le_card sub).trans Finset.card_image_le)
    (Finset.card_erase_lt_of_mem (D.mem_levels.mpr ⟨x, hx.1, hx.2.1, rfl⟩))

end Cardinals.ExpressionColors.Ranked.Domain
