module
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section

/-! Replay Windows. Bits have zero-based indices, cuts count bits already read.
A = true. Policies use just the free opponent bits. The policy's own earlier
bits are determined by those bits. A sees j bits, B sees j+1. -/
set_option autoImplicit false
namespace Replay

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Stream := ℕ → Bool

def trunc {n : ℕ} (w : Word n) (l : ℕ) (h : l ≤ n) : Word l :=
  fun i => w ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩

def obs (a : Bool) (j : ℕ) : ℕ := if a then j else j+1

theorem obs_le (a : Bool) {n : ℕ} (j : Fin n) : obs a j.val ≤ n := by
  unfold obs
  split <;> omega

structure Policy (n : ℕ) where
  side : Bool
  act : (j : Fin n) → Word (obs side j.val) → Bool

def Policy.reply {n : ℕ} (p : Policy n) (w : Word n) : Word n :=
  fun j => p.act j (trunc w _ (obs_le p.side j))

abbrev Label (d l : ℕ) := Word l → Word l → (Fin d → Word l) → Bool
abbrev Table (d n : ℕ) := (j : Fin n) → Label d (j.val+1)
abbrev Board (d n : ℕ) := (j : Fin n) → Word (j.val+1) → Label d (j.val+1)

def sectionAt {d n : ℕ} (F : Board d n) (s : Word n) : Table d n :=
  fun j => F j (trunc s _ j.isLt)

def zero (n : ℕ) : Word n := fun _ => false
def blank (d n : ℕ) : Table d n := fun _ _ _ _ => false
def idle (n : ℕ) : Policy n := ⟨true, fun _ _ => false⟩

def output {d n : ℕ} (P : Table d n) (x y : Word n) (zs : List (Word n)) : Word n :=
  fun j => P j (trunc x _ j.isLt) (trunc y _ j.isLt)
    (fun i => trunc (zs.getD i.val (zero n)) _ j.isLt)

structure Row (W : Type) where
  side : Bool
  word : W

/-- A residual play. Its output function has the earlier inputs already fixed. -/
structure Job (W : Type) where
  side : Bool
  turn : Bool
  left : ℕ
  out : List W → W

abbrev Ticket (W : Type) := W → Job W

def register {d n : ℕ} (P : Table d n) (p : Policy n) : Ticket (Word n) :=
  fun w => ⟨p.side, true, d, if p.side then output P (p.reply w) w
                               else output P w (p.reply w)⟩

variable {W : Type}

def Job.next (J : Job W) (z : W) : Job W :=
  ⟨J.side, !J.turn, J.left - 1, fun zs => J.out (z :: zs)⟩

def Job.row (J : Job W) : Row W := ⟨J.side, J.out []⟩

abbrev Post (W : Type) := Row W → List (Job W) → Prop

/-- Minimax from the next word. All calls start with fuel J.left.
Save the current boundary before moving, even on a replay. -/
def Tail : ℕ → Job W → List (Job W) → Post W → Prop
  | 0, J, S, K => K J.row S
  | r+1, J, S, K =>
    if J.turn = J.side then ∃ z, Tail r (J.next z) (J :: S) K
    else ∀ z, Tail r (J.next z) (J :: S) K

def Play (B : List (Ticket W)) (S : List (Job W)) (K : Post W) : Prop :=
  (∀ f ∈ B, ∀ w, Tail (f w).left (f w) S K) ∧
  (∀ J ∈ S, Tail J.left J S K)

def Hit {n : ℕ} (w : Word n) (a b : ℕ) : Prop :=
  ∃ j : Fin n, a ≤ j.val ∧ j.val < b ∧ w j = true

def Check {n : ℕ} (R : List (Row (Word n))) (a b : ℕ) : Prop :=
  a < b ∧ b ≤ n ∧ ∀ r ∈ R, Hit r.word a b ↔ r.side = true

/-- Registration game just before a new table is supplied. -/
def Win (d : ℕ) {n : ℕ} : ℕ → ℕ → List (Ticket (Word n)) → List (Job (Word n)) →
    List (Row (Word n)) → Prop
  | 0, _, _, _, _ => True
  | k+1, a, B, S, R => ∀ P : Table d n, ∃ p : Policy n,
    Play (register P p :: B) S fun r S' =>
      ∃ b, Check R a b ∧ Win d k b (register P p :: B) S' (r :: R)

/-- Feedback game just after a designation. The inherited score and the
new designation are independent. No new registration before the play. -/
def Feedback {d n : ℕ} (F : Board d n) : ℕ → ℕ → List (Ticket (Word n)) →
    List (Job (Word n)) → List (Row (Word n)) → Prop
  | 0, _, _, _, _ => True
  | k+1, a, B, S, R => Play B S fun r S' =>
      ∃ p : Policy n, ∃ b, Check R a b ∧
        Feedback F k b (register (sectionAt F r.word) p :: B) S' (r :: R)

def q (d k n : ℕ) : Prop := Win d (n := n) k k [] [] []
def RWin (d k n : ℕ) : Prop := ∀ F : Board d n, ∃ p : Policy n,
  Feedback F k k [register (sectionAt F (zero n)) p] [] []
def Qd (d : ℕ) : Prop := ∀ k : ℕ, 0 < k → ∃ n, k < n ∧ q d k n
def RWd (d : ℕ) : Prop := ∀ k : ℕ, 0 < k → ∃ n, k < n ∧ RWin d k n
def Q : Prop := ∀ k : ℕ, 0 < k → ∃ n, k < n ∧ q k k n
def RW : Prop := ∀ k : ℕ, 0 < k → ∃ n, k < n ∧ RWin k k n

theorem Tail.mono {K L : Post W} (h : ∀ r S, K r S → L r S)
    {k : ℕ} {J : Job W} {S : List (Job W)} (ht : Tail k J S K) : Tail k J S L := by
  induction k generalizing J S with
  | zero => exact h _ _ ht
  | succ k ih =>
    rw [Tail] at ht ⊢
    split at ht <;> rename_i e
    · obtain ⟨z,hz⟩ := ht
      rw [ite_eq_left e]
      exact ⟨z, ih hz⟩
    · rw [ite_eq_right e]
      exact fun z => ih (ht z)

theorem Play.mono {K L : Post W} {B : List (Ticket W)} {S : List (Job W)}
    (hp : Play B S K) (h : ∀ r S, K r S → L r S) : Play B S L :=
  ⟨fun f hf w => Tail.mono h (hp.1 f hf w), fun J hJ => Tail.mono h (hp.2 J hJ)⟩

/-- Compute the virtual cut privately before choosing the next designation.
No Challenger move intervenes. This direction costs no extra rounds. -/
theorem feedback_of_win {d n k a : ℕ} {B S R} (F : Board d n)
    (hw : Win d (n := n) k a B S R) (s : Word n) :
    ∃ p, Feedback F k a (register (sectionAt F s) p :: B) S R := by
  induction k generalizing a B S R s with
  | zero => exact ⟨idle n, trivial⟩
  | succ k ih =>
    rw [Win] at hw
    obtain ⟨p,hp⟩ := hw (sectionAt F s)
    refine ⟨p, ?_⟩
    rw [Feedback]
    apply hp.mono
    rintro r S' ⟨b,hb,hk⟩
    obtain ⟨p',hp'⟩ := ih hk r.word
    exact ⟨p',b,hb,hp'⟩

theorem RWin_of_q {d k n : ℕ} (h : q d k n) : RWin d k n :=
  fun F => feedback_of_win F h (zero n)

theorem RW_of_Q (h : Q) : RW := by
  intro k hk
  obtain ⟨n,hn,hq⟩ := h k hk
  exact ⟨n,hn,RWin_of_q hq⟩

end Replay
