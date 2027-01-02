module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators

/-! The fourth-mark question of singular.md §1. All positions used in tests start at one. -/

@[expose] public section
namespace Cardinals.FourthMark

/-- The subtype of the domain makes repeated starts impossible. -/
structure Part (X Y : Type) (k : ℕ) where
  dom : Finset X
  width : dom.card = k
  val : ↥dom → Y

variable {X Y : Type} {n k : ℕ}

def Part.Conflict (p q : Part X Y k) : Prop :=
  ∃ x : X, ∃ hp : x ∈ p.dom, ∃ hq : x ∈ q.dom, p.val ⟨x,hp⟩ ≠ q.val ⟨x,hq⟩

def Part.Realized (p : Part X Y k) (f : X → Y) : Prop :=
  ∀ x : ↥p.dom, f x = p.val x

theorem Part.Conflict.disjoint {p q : Part X Y k} (h : p.Conflict q)
    {f : X → Y} (hp : p.Realized f) (hq : q.Realized f) : False := by
  obtain ⟨x, hx, hy, ne⟩ := h
  exact ne ((hp ⟨x,hx⟩).symm.trans (hq ⟨x,hy⟩))

/-- false = A (odd turns), true = B (even turns). -/
abbrev Row (n : ℕ) := Bool → Fin n → Bool

def pos (s : Bool) (i : Fin n) : ℕ := 2 * i.val + (if s then 2 else 1)

def Agree (x y : Row n) (l : ℕ) : Prop :=
  ∀ s i, pos s i ≤ l → x s i = y s i

def First (x y : Row n) (j : ℕ) : Prop :=
  (∃ s i, pos s i = j ∧ x s i ≠ y s i) ∧ Agree x y (j - 1)

def through (T : Finset ℕ) (h : ℕ) := T.filter (· ≤ h)

def columns (k n : ℕ) :=
  ((Finset.range n).image Nat.succ).powerset.filter fun T => (through T k).Nonempty

abbrev Col (k n : ℕ) := ↥(columns k n)
abbrev Start (k n : ℕ) := Row n × Col k n
abbrev Diagram (k n : ℕ) := Part (Start k n) (Col k n) k
abbrev Family (k n : ℕ) := Set (Diagram k n)

/-- Lexicographic comparison of characteristic strings, with a one winning. -/
def LexLE (T S : Finset ℕ) : Prop :=
  T = S ∨ ∃ j ∈ S, j ∉ T ∧ through T (j-1) = through S (j-1)

def Mark (r : ℕ) (S : Finset ℕ) (j : ℕ) : Prop :=
  j ∈ S ∧ (through S (j-1)).card + 1 = r

def Stop (a h : ℕ) (p : Start k n) (S : Col k n) : Prop :=
  S.val = through p.2.val h ∧ through S.val a = S.val

def Advance (a h : ℕ) (p : Start k n) (S : Col k n) : Prop :=
  LexLE (through p.2.val h) (through S.val h) ∧ a < (through S.val h).card

def Source (F : Family k n) (p : Start k n) : Prop :=
  ∃ D ∈ F, p ∈ D.dom

def Incident (F : Family k n) (h : ℕ) (p : Start k n) (S : Col k n) : Prop :=
  ∃ q, Source F q ∧ Agree p.1 q.1 (2*h) ∧ through S.val h = through q.2.val h

def PairRule (r : ℕ) (x y : Row n) (S T : Col k n) : Prop :=
  (x = y ∧ S = T) ∨
  (x ≠ y ∧ ∃ j u v, First x y j ∧ Mark r S.val u ∧ Mark r T.val v ∧
    u % 2 = j % 2 ∧ v % 2 = j % 2)

def Pass (r : ℕ) (F : Family k n) (D : Diagram k n) (a h : ℕ) : Prop :=
  (∀ p : ↥D.dom, Incident F h p (D.val p) ∧
    (Stop a h p (D.val p) ∨ Advance a h p (D.val p))) ∧
  ∀ p q : ↥D.dom, Advance a h p (D.val p) → Advance a h q (D.val q) →
    PairRule r p.val.1 q.val.1 (D.val p) (D.val q)

def Rich (F : Family k n) : Prop :=
  ∀ R : Finset (Row n), R.card = 2^n →
    ∃ D : Fin (Fintype.card (Col k n) ^ k) → Diagram k n,
      (∀ i, D i ∈ F) ∧ (∀ i, ∀ p ∈ (D i).dom, p.1 ∈ R) ∧
      ∀ i j, i ≠ j → (D i).Conflict (D j)

def Success (F : Family k n) : Prop :=
  ∃ D ∈ F, ∃ a h, k ≤ a ∧ a < h ∧ h ≤ n ∧ Pass 4 F D a h

def A4 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ n : ℕ, k < n ∧ ∀ F : Family k n, Rich F → Success F

end Cardinals.FourthMark
