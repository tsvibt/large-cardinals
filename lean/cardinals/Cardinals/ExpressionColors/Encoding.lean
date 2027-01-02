module

public import Cardinals.ExpressionColors.Terms
public import Mathlib.Logic.Equiv.Finset

/-! A concrete exhaustive enumeration for §1. The round trips concern raw
syntax and never ask whether two terms are equationally equivalent. -/
@[expose] public section
namespace Cardinals.ExpressionColors

deriving instance DecidableEq for Term

inductive Constraint (ι : Type)
  | unit (C : Ctx ι) (x : Term ι)
  | zero (C : Ctx ι) (x : Term ι)
  | ld (C : Ctx ι) (x y z : Term ι)
  | closed (x y : Term ι)
  | test (x y : Term ι)
  | mark (q : ι) (y : Term ι)

variable {ι : Type}

namespace Term

/-- Postfix notation. The token none combines the top two stack entries. -/
def write : Term ι → List (Option (Option ι))
  | .e => [some none]
  | .letter i => [some (some i)]
  | .mul x y => x.write ++ y.write ++ [none]

def step : List (Term ι) → Option (Option ι) → List (Term ι)
  | ts, some none => .e :: ts
  | ts, some (some i) => .letter i :: ts
  | y :: x :: ts, none => .mul x y :: ts
  | _, none => []

theorem read_write (t : Term ι) (ts : List (Term ι)) :
    t.write.foldl step ts = t :: ts := by
  induction t generalizing ts with
  | e | letter => rfl
  | mul x y ih jh => rw [write, List.foldl_append, List.foldl_append, ih, jh]; rfl

instance [Encodable ι] : Encodable (Term ι) :=
  Encodable.ofLeftInverse write (fun l => (l.foldl step []).headD .e)
    (fun t => by rw [read_write]; rfl)

end Term

namespace Ctx

def write : Ctx ι → List (Bool × Term ι)
  | .hole => []
  | .left C y => (false, y) :: C.write
  | .right C y => (true, y) :: C.write

def read : List (Bool × Term ι) → Ctx ι
  | [] => .hole
  | (false, y) :: l => .left (read l) y
  | (true, y) :: l => .right (read l) y

instance [Encodable ι] : Encodable (Ctx ι) :=
  Encodable.ofLeftInverse write read (by intro C; induction C <;> simp_all [write, read])

end Ctx

namespace Constraint

abbrev Code (ι : Type) := Nat × Ctx ι × Term ι × Term ι × Term ι × Option ι

def write : Constraint ι → Code ι
  | .unit C x => (0, C, x, .e, .e, none)
  | .zero C x => (1, C, x, .e, .e, none)
  | .ld C x y z => (2, C, x, y, z, none)
  | .closed x y => (3, .hole, x, y, .e, none)
  | .test x y => (4, .hole, x, y, .e, none)
  | .mark q y => (5, .hole, y, .e, .e, some q)

def read : Code ι → Constraint ι
  | (0, C, x, _, _, _) => .unit C x
  | (1, C, x, _, _, _) => .zero C x
  | (2, C, x, y, z, _) => .ld C x y z
  | (3, _, x, y, _, _) => .closed x y
  | (5, _, y, _, _, some q) => .mark q y
  | (_, _, x, y, _, _) => .test x y

instance [Encodable ι] : Encodable (Constraint ι) :=
  Encodable.ofLeftInverse write read (by intro c; cases c <;> rfl)

end Constraint
end Cardinals.ExpressionColors
