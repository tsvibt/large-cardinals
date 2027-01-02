module

public import Cardinals.ExpressionColors.Quotient
public import Mathlib.Logic.Equiv.Defs

/-! Numbering the elements of an actual algebra, Part A Theorem 3. -/
@[expose] public section
namespace Cardinals.ExpressionColors.Ranked

variable {α β : Type} {s : Nat} (A : Ranked α s)

theorem lt_iff (x y : α) : A.toTable.lt x y ↔ A.level x < A.level y :=
  (not_congr (A.test y x)).trans Nat.not_le

theorem tie_of_eq {x y : α} (eq : A.level x = A.level y) : A.toTable.tie x y :=
  ⟨(A.test _ _).mpr (Nat.le_of_eq eq), (A.test _ _).mpr (Nat.le_of_eq eq.symm)⟩

def relabel (f : α ≃ β) : Ranked β s :=
  rankedOfTest (f A.e) (fun x y => f (A.op (f.symm x) (f.symm y)))
    (fun x => A.level (f.symm x))
    (by intro x; simp [A.unit_left])
    (by intro x; simp [A.zero_right])
    (by intro x y z; simp only [Equiv.symm_apply_apply]; rw [A.ld])
    (fun _ => A.bound _)
    (by intro x; rw [A.top]; exact f.symm_apply_eq)
    (by intro x y; simp [A.test])

theorem relabel_level (f : α ≃ β) (x : α) : (A.relabel f).level (f x) = A.level x :=
  congrArg A.level (f.symm_apply_apply x)

theorem relabel_op (f : α ≃ β) (x y : α) : (A.relabel f).op (f x) (f y) = f (A.op x y) := by
  change f (A.op (f.symm (f x)) (f.symm (f y))) = _
  rw [f.symm_apply_apply, f.symm_apply_apply]

end Cardinals.ExpressionColors.Ranked
