module
public import Replay.ClockTable

@[expose] public section

/-! A numerical certificate of a winning position in the registration game.
All number variables, including the budget and every ledger, range over
the host. The depth d and the prefixes of at most d whole words are the
only external lengths. The verifier asks for a closed set of positions,
with transitions to positions of strictly smaller budget. -/
set_option autoImplicit false
namespace Replay.Host
variable {X : Type} [LinearOrder X] {R : Probe X}

/-- The horizon and the length used to address table and strategy codes.
Short caps cause collisions, hence additional obligations on the checker. -/
structure Format (B : Binary R) where
  N : X
  cap : X
  d : ℕ

structure Record (X : Type) where
  time : X
  book : X
  saves : X
  rows : X

namespace Format
variable {B : Binary R} (F : Format B)

def num (R : Probe X) : ℕ → X
  | 0 => R.ops.base
  | k+1 => R.ops.next (num R k)

def old (R : Probe X) (x y : X) : Prop :=
  ∀ i, R.digit x i = true → R.digit y i = true

def ticket (b p a : X) : Prop :=
  R.digit b (R.pair (B.key p F.cap) (B.key a F.cap)) = true

def saved (s p a w : X) (zs : List X) : Prop :=
  R.digit s (R.pack (num R zs.length :: B.key p F.cap :: B.key a F.cap ::
    B.key w F.N :: zs.map (fun z => B.key z F.N))) = true

def row (s a u : X) : Prop :=
  R.digit s (R.pair (B.key a (R.ops.next R.ops.base)) (B.key u F.N)) = true

def marked (V k : X) (s : Record X) : Prop :=
  R.digit V (R.pack [F.N,F.cap,k,s.time,s.book,s.saves,s.rows]) = true

def inspect (s : Record X) (t : X) : Prop :=
  s.time < t ∧ t ≤ F.N ∧ ∀ a u, F.row s.rows a u →
    (Lower.Flash R.digit u s.time t ↔ R.digit a R.ops.base = true)

def output (p a w : X) (zs : List X) (v u : X) : Prop :=
  let b := R.digit a R.ops.base
  (∀ j, j < F.N → R.digit v j = B.move b a w j) ∧
    ∀ j, j < F.N → R.digit u j = R.digit p
      (B.index j ((if b then v else w) :: (if b then w else v) :: zs))

/-- P and A are the newly registered pair. The current play may use a
different pair p,a, including when resumed from an old prefix. -/
def finish (V k : X) (s : Record X) (P A p a w : X) (zs : List X) (S : X) : Prop :=
  ∀ v u, F.output p a w zs v u →
    ∃ t b r, F.inspect s t ∧ old R s.book b ∧ F.ticket b P A ∧
      old R s.rows r ∧ F.row r a u ∧ F.marked V k ⟨t,b,S,r⟩


def fight (V k : X) (s : Record X) (P A p a w : X) : ℕ → Bool → List X → X → Prop
  | 0, _, zs, S => F.finish V k s P A p a w zs S
  | m+1, turn, zs, S =>
    ∃ T, old R S T ∧ F.saved T p a w zs ∧
      ((R.digit a R.ops.base = turn →
        ∃ z, fight V k s P A p a w m (!turn) (zs ++ [z]) T) ∧
       (R.digit a R.ops.base ≠ turn →
        ∀ z, fight V k s P A p a w m (!turn) (zs ++ [z]) T))

def turnAt : ℕ → Bool
  | 0 => true
  | m+1 => !(turnAt m)

def step (V k : X) (s : Record X) : Prop :=
  ∀ P, ∃ A,
    (∀ w, F.fight V k s P A P A w F.d true [] s.saves) ∧
    (∀ p a w, F.ticket s.book p a → F.fight V k s P A p a w F.d true [] s.saves) ∧
    ∀ p a w, ∀ zs : List X, zs.length < F.d → F.saved s.saves p a w zs →
      F.fight V k s P A p a w (F.d - zs.length) (turnAt zs.length) zs s.saves

def valid (K V : X) : Prop :=
  F.marked V K ⟨K,R.ops.base,R.ops.base,R.ops.base⟩ ∧
    ∀ k t b S r, F.marked V (R.ops.next k) ⟨t,b,S,r⟩ → F.step V k ⟨t,b,S,r⟩

end Format
end Replay.Host
