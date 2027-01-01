module
public import Replay.Probe

@[expose] public section

/-! Extra functions and properties of binary arithmetic used to read
and write prefixes. The first-order axioms are in ArithmeticBase. -/
set_option autoImplicit false
namespace Replay.Host
variable {X : Type} [LinearOrder X]

/-- The key for the first k bits of w includes a leading 1. -/
structure Binary (R : Probe X) where
  key : X → X → X
  zero : ∀ j, R.digit R.ops.base j = false
  single : ∀ i j, R.digit (R.exp i) j = true ↔ j = i
  range : ∀ w k, R.exp k ≤ key w k ∧ key w k < R.exp (R.ops.next k)
  low : ∀ w k j, j < k → R.digit (key w k) j = R.digit w j
  unique : ∀ w k r, R.exp k ≤ r → r < R.exp (R.ops.next k) →
    (∀ j, j < k → R.digit r j = R.digit w j) → r = key w k
  write : ∀ w i (b : Bool), ∃ v, R.digit v i = b ∧ ∀ j, j < i → R.digit v j = R.digit w j
  decode : ∀ w t, (∀ j, j ≤ t → R.digit w j = false) → R.dec w t = R.ops.base
  first : ∀ w t i, i ≤ t → R.digit w i = true → (∀ j, j < i → R.digit w j = false) →
    R.dec w t = i

namespace Binary
variable {R : Probe X}

def move (B : Binary R) (b : Bool) (a w j : X) :=
  R.digit a (B.key w (if b then j else R.ops.next j))

end Binary
end Replay.Host
