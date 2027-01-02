module

public import Cardinals.ExpressionColors.Transport

/-! Evaluation respects all single rewrites in all contexts. -/
@[expose] public section
namespace Cardinals.ExpressionColors

variable {ι α : Type} {s : Nat} (A : Ranked α s) (g : ι → α)

theorem eval_context (C : Ctx ι) {x y : Term ι}
    (eq : x.eval A.toTable g = y.eval A.toTable g) :
    (C.fill x).eval A.toTable g = (C.fill y).eval A.toTable g := by
  induction C generalizing x y with
  | hole => exact eq
  | left C z ih => exact ih (congrArg (fun u => A.op u (z.eval A.toTable g)) eq)
  | right C z ih => exact ih (congrArg (A.op (z.eval A.toTable g)) eq)

theorem evaluation : Rules s (fun t => A.level (t.eval A.toTable g)) where
  bound _ := A.bound _
  unit _ C := congrArg A.level (eval_context A g C (A.unit_left _))
  zero _ C := congrArg A.level (eval_context A g C (A.zero_right _))
  ld _ _ _ C := congrArg A.level (eval_context A g C (A.ld _ _ _))
  closed x y hy := by
    exact (A.top _).mpr (by rw [Term.eval, (A.top _).mp hy, A.zero_right])
  test x y := (A.top _).trans (A.test _ _)

end Cardinals.ExpressionColors
