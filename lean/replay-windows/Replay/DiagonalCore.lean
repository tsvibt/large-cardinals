module
public import Replay.UniformDecode

@[expose] public section

/-! Interface between padding the table and projecting the game.
The real ledger names a padded table f p. The virtual play reads p.
After the last visible move there may be additional saved positions. -/
set_option autoImplicit false
namespace Replay.Host.Diagonal
open Uniform
variable {X : Type} [LinearOrder X] {R : Probe X}

def fight {B : Binary R} (F : Format B) (f : X → X) (V k : X) (s : Record X)
    (P A p a w : X) : ℕ → Bool → List X → X → Prop
  | 0, _, zs, S => ∃ T, Format.old R S T ∧ F.finish V k s (f P) A p a w zs T
  | m+1, turn, zs, S =>
    ∃ T, Format.old R S T ∧ F.saved T (f p) a w zs ∧
      ((R.digit a R.ops.base = turn →
        ∃ z, fight F f V k s P A p a w m (!turn) (zs ++ [z]) T) ∧
       (R.digit a R.ops.base ≠ turn →
        ∀ z, fight F f V k s P A p a w m (!turn) (zs ++ [z]) T))

def Compress (B : Binary R) (U : Spec X) (V : X) (d : ℕ) (f : X → X) : Prop :=
  ∀ k s P A p a w (zs : List X) S, zs.length ≤ d →
    tail B U V k s (f P) A (f p) a w (Format.num R zs.length) (code B U.N zs) S →
    fight (Format.mk (B := B) U.N U.cap d) f V k s P A p a w (d-zs.length)
      (Format.turnAt zs.length) zs S

variable {B : Binary R} {U : Spec X} {d : ℕ} (h : R.Laws)
  (hc : closed B U) (hd : Format.num R d ≤ U.D)
include h hc hd in
theorem prefix_closed (zs : List X) (hz : zs.length ≤ d) :
    rep B U (Format.num R zs.length) (code B U.N zs) ∧
    ∀ w, add B U (Format.num R zs.length) (code B U.N zs) w (code B U.N (zs ++ [w])) := by
  induction zs with
  | nil => exact ⟨hc.1,hc.2.1⟩
  | cons x xs ih =>
    have lt : xs.length < d := hz
    obtain ⟨hl,ha⟩ := ih lt.le
    obtain ⟨l,a,_⟩ := hc.2.2.2 (Format.num R xs.length) (code B U.N xs) x
      ((num_lt h lt).trans_le hd)
    exact ⟨l hl,fun w => a w _ (ha w)⟩

end Replay.Host.Diagonal
