module
public import Replay.Certificate
public import Replay.EncodeBits

@[expose] public section

/-! Arithmetic feedback at a fixed depth. The only choice of a
section comes from feeding the actual output back to the board.
A policy is chosen for this section at the end of the round.
The polarity of the new row still comes from the old policy. -/
set_option autoImplicit false
namespace Replay.Host.Relay

variable {X : Type} [LinearOrder X] {R : Probe X} {B : Binary R}

def sectionCode (B : Binary R) (N G u p : X) : Prop :=
  ∀ j, j < N → ∀ Y, R.digit p (R.pair j Y) =
    R.digit G (R.pair (B.key u (R.ops.next j)) (R.pair j Y))

variable (F : Format B)

def finish (G V k : X) (s : Record X) (p a w : X) (zs : List X) (S : X) : Prop :=
  ∀ v u, F.output p a w zs v u →
    ∃ P A t b r, sectionCode B F.N G u P ∧ F.inspect s t ∧ Format.old R s.book b ∧
      F.ticket b P A ∧ Format.old R s.rows r ∧ F.row r a u ∧ F.marked V k ⟨t,b,S,r⟩

def fight (G V k : X) (s : Record X) (p a w : X) : ℕ → Bool → List X → X → Prop
  | 0, _, zs, S => finish F G V k s p a w zs S
  | m+1, turn, zs, S =>
    ∃ T, Format.old R S T ∧ F.saved T p a w zs ∧
      ((R.digit a R.ops.base = turn →
        ∃ z, fight G V k s p a w m (!turn) (zs ++ [z]) T) ∧
       (R.digit a R.ops.base ≠ turn →
        ∀ z, fight G V k s p a w m (!turn) (zs ++ [z]) T))

def step (G V k : X) (s : Record X) : Prop :=
  (∀ p a w, F.ticket s.book p a → fight F G V k s p a w F.d true [] s.saves) ∧
  ∀ p a w, ∀ zs : List X, zs.length < F.d → F.saved s.saves p a w zs →
    fight F G V k s p a w (F.d - zs.length) (Format.turnAt zs.length) zs s.saves

def valid (G K V : X) : Prop :=
  (∃ P A b, sectionCode B F.N G R.ops.base P ∧ F.ticket b P A ∧
    F.marked V K ⟨K,b,R.ops.base,R.ops.base⟩) ∧
  ∀ k t b S r, F.marked V (R.ops.next k) ⟨t,b,S,r⟩ → step F G V k ⟨t,b,S,r⟩

end Replay.Host.Relay
