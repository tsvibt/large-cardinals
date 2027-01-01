module
public import Replay.Reflection

@[expose] public section

/-! Semantics of the two-sorted language over arbitrary ordered arithmetic.
No element of either sort needs to have a representative in a product of
standard finite games. In particular a counterexample in the number sort
can be nonstandard. -/
set_option autoImplicit false
namespace Replay.Host
open Logic Product.Family

structure Model (X S : Type) [LinearOrder X] where
  ops : Operations X
  exp : X → X
  digit : X → X → Bool
  empty : S
  mem : S → X → Bool
  ext : Function.Injective mem

namespace Model

variable {X S : Type} [LinearOrder X] (M : Model X S)

def eval (p : Two) (ns : List X) (ss : List S) : Prop :=
  let u := fun i => ns.getD i M.ops.base
  let v := fun i => ss.getD i M.empty
  match p with
  | .isZero x => u x = M.ops.base
  | .succ x y => M.ops.next (u x) = u y
  | .plus x y z => M.ops.plus (u x) (u y) = u z
  | .times x y z => M.ops.times (u x) (u y) = u z
  | .power x y => M.exp (u x) = u y
  | .bit x y => M.digit (u x) (u y) = true
  | .eq x y => u x = u y
  | .lt x y => u x < u y
  | .mem x A => M.mem (v A) (u x) = true
  | .neg p => ¬ eval p ns ss
  | .conj p q => eval p ns ss ∧ eval q ns ss
  | .exNum p => ∃ x, eval p (x :: ns) ss
  | .exSet p => ∃ A, eval p ns (A :: ss)

/-- The length of the visible prefix includes B's current input. -/
def Addressed (b : Bool) (x : S) (j r : X) : Prop :=
  let k := if b then j else M.ops.next j
  M.exp k ≤ r ∧ r < M.exp (M.ops.next k) ∧ ∀ l, l < k → M.digit r l = M.mem x l

def Reads (b : Bool) (c x y : S) : Prop :=
  M.mem c M.ops.base = b ∧
  ∀ j, ∃ r, M.Addressed b x j r ∧ M.mem c r = M.mem y j

def TapeWins (P : S → S → Prop) (b : Bool) (c : S) : Prop :=
  M.mem c M.ops.base = b ∧ ∀ x y, M.Reads b c x y →
    ((if b then P y x else P x y) ↔ b = true)

def Determined (P : S → S → Prop) : Prop := ∃! b, ∃ c, M.TapeWins P b c

end Model
end Replay.Host
