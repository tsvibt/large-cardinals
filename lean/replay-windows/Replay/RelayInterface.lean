module
public import Replay.RelayUnfold
public import Replay.DiagonalPad
public import Replay.DiagonalBounds
public import Replay.RelayVariable

@[expose] public section

/-! A feedback board on a nonstandard horizon, viewed through d
ordinary whole-word moves. Starts are words, not table numbers. -/
set_option autoImplicit false
namespace Replay.Host.Relay
open Lower
variable {X : Type} [LinearOrder X] {R : Probe X} {B : Binary R}

def Next (L : Launch X X X) (R : Probe X) (N : X)
    (win : Verdict X X) (k : X) (s : Ledger X X) : Post X :=
  fun r S => ∃ A b, Inspect R.digit N s b ∧ win k (s.push (L r.word A) r S b)

def Moves (L : Launch X X X) (R : Probe X) (N : X) (win : Verdict X X) : Prop :=
  ∀ k s, win (R.ops.next k) s →
    (∀ f, s.book f → ∀ w, Tail (f w).left (f w) [] (Next L R N win k s)) ∧
    ∀ J, s.saved J → Tail J.left J [] (Next L R N win k s)

def Ready (L : Launch X X X) (R : Probe X) (N K : X) : Prop :=
  ∃ win, Moves L R N win ∧ ∃ A, win K (seed K (L R.ops.base A))

def Issue (R : Probe X) (N u : X) : Prop :=
  ∀ j, j < N → R.digit j R.ops.base = true → R.digit u j = true

def issued (L : Launch X X X) (R : Probe X) (N : X) :
    Launch {u // Issue R N u} X X := fun u => L u.val

structure Control (L : Launch X X X) (R : Probe X) (N : X) : Prop where
  agree : ∀ u v, (∀ j, j < N → R.digit u j = R.digit v j) → L u = L v
  side : ∀ a w, (L R.ops.base a w).side = R.digit a R.ops.base
  forced : ∀ a w zs, Issue R N ((L R.ops.base a w).out zs)
  copy : ∀ a, R.digit a R.ops.base = true → ∀ w, Issue R N w → ∀ zs j, j < N →
    R.digit ((L R.ops.base a w).out zs) j = R.digit w j
  clock : ∀ m, R.ops.next R.ops.base < m → m < N → R.digit m R.ops.base = false →
    ∃ u, Issue R N u ∧ ∀ a, ClockRows R.digit R.exp N m (L u a)

structure Label (B : Binary R) (d : ℕ) where
  read : X → List X → Prop
  causal : ∀ t xs ys, xs.length = d+3 → ys.length = d+3 →
    (∀ i j, j ≤ t → R.digit (xs.getD i R.ops.base) j = R.digit (ys.getD i R.ops.base) j) →
      (read t xs ↔ read t ys)
  form : ∀ {W : Type} [Frame X W] (t : W → X) (xs : List (W → X)), B.Term t →
    (∀ g ∈ xs, B.Term g) → B.Form (fun z => read (t z) (xs.map (fun g => g z)))

def Realizes {d : ℕ} (D : Label B d) (N : X) (L : Launch X X X) : Prop :=
  ∀ u a w, let b := R.digit a R.ops.base
           let J := L u a w
           J.left = d ∧ J.turn = true ∧ J.side = b ∧
           ∃ v, (∀ j, j < N → R.digit v j = B.move b a w j) ∧
             ∀ zs j, j < N → (R.digit (J.out zs) j = true ↔
               D.read j (u :: (if b then v else w) :: (if b then w else v) ::
                 Binary.normalize R d zs))

end Replay.Host.Relay

namespace Replay.Host.Relay
variable {X : Type} [LinearOrder X] {R : Probe X}

/-- A physical board reads the virtual table for the start word,
independently of any extra columns after d visible moves. -/
def Padded (B : Binary R) (N H : X) (d : ℕ) (G : X) (f : X → X) : Prop :=
  ∀ u p, sectionCode B N G u p → ∀ j, j < N → ∀ xs : List X, xs.length = d+2 →
    ∀ Y, Y ≤ H →
    R.digit p (Diagonal.glue R (j :: xs.map (fun x => B.key x (R.ops.next j))) Y) =
      R.digit (f u) (B.index j xs)

end Replay.Host.Relay
