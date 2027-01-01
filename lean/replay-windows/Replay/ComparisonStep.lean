module
public import Replay.RankTransport

@[expose] public section

/-! Separate the extension problem on finite positions from the
iteration-tree theorem about ordinal maps. No extension premise
quantifies over branches of a measure tower. -/
set_option autoImplicit false
namespace Replay.Hom.Comparison
open Code ClosedGame Filter Descent

variable {I J Y K : Type} {L : Ranks}

def address (v : List ℕ) := Ordered.encode v.reverse

/-- Possible finite iteration trees. The maps used on the two parts
come from the state where the child is first introduced. -/
structure Frame (L : Ranks) where
  State : Type 1
  root : State → Prop
  step : ℕ → State → State → Prop
  along : State → L.carrier → L.carrier
  across : State → List ℕ → L.carrier → L.carrier

namespace Frame
variable (D : Frame L)

def maps (s : ℕ → D.State) : Maps L where
  even i := D.along (s (i+1))
  odd v := D.across (s (address v)) v

/-- This part mentions only iterations and ordinal descent. -/
def Iterable : Prop :=
  ∀ s : ℕ → D.State, D.root (s 0) → (∀ i, D.step i (s i) (s (i+1))) → Sound (D.maps s)

end Frame

/-- A state stores the two kinds of distinguished point. The odd
points indexed by words introduced earlier must stay unchanged.
Only the currently scheduled comparison is needed at each stage. -/
structure Construction (J : Type) {T : WeakTower I Y} (S : Support T)
    (D : Frame L) (r : K → K → Prop) (d : Label Y K) where
  even : D.State → Point (Label Y K) L
  odd : D.State → List ℕ → Point Y L
  legal : ℕ → Window → D.State → Prop
  start : ∀ w, ∃ s, ∀ p, window p 0 = w → D.root s ∧ legal 0 w s
  advance : ∀ i s w, ∃ t, ∀ p, window p (i+1) = w → legal i (window p i) s →
    D.step i s t ∧ legal (i+1) w t ∧ Projects (even s) (even t) i ∧
    Factor (even s) (even t) i (D.along t) ∧
    ∀ v, address v ≤ i → odd t v = odd s v
  length : ∀ p n s, legal n (window p n) s →
    ∀ᶠ w in (even s).μ.toFilter, w.length = n+1
  countable : ∀ p n s, legal n (window p n) s → Intersects ℕ (even s).μ
  complete : ∀ p n s, legal n (window p n) s → Intersects J (even s).μ
  compare : ∀ p n s, legal n (window p n) s → ∀ u k, slot u (k+1) = n →
    ∀ᶠ w in (even s).μ.toFilter,
      lower T r p u k (w.getD (slot u (k+1)) d) (w.getD (slot u k) d)
  member : ∀ p n s, legal n (window p n) s → ∀ u i, slot u i = n →
    ∀ᶠ w in (odd s (past u (i+1))).μ.toFilter, S.atNode p u i w
  move : ∀ p n s, legal n (window p n) s → ∀ u i, slot u (i+1) = n →
    Factor (odd s (past u (i+1))) (odd s (past u (i+2))) i (D.across s (past u (i+2)))

namespace Construction
noncomputable section
variable {D : Frame L} {T : WeakTower I Y} {S : Support T}
  {r : K → K → Prop} {d : Label Y K} (C : Construction J S D r d)

def trim (w : Window) (i : ℕ) : Window :=
  (w.1.take (i+1),w.2.1.take i,w.2.2.map fun z => z.take (i+1))

theorem trim_window (p : Public) (i : ℕ) : trim (window p (i+1)) i = window p i := by
  simp only [trim,window,List.map_map,Function.comp_def,past_take _ (Nat.le_succ _)]

/-- The choice depends on a finite window, even when many plays share it. -/
def build : ℕ → Window → D.State
  | 0, w => Classical.choose (C.start w)
  | i+1, w => Classical.choose (C.advance i (build i (trim w i)) w)

def run (p : Public) (i : ℕ) := C.build i (window p i)

theorem initial (p : Public) :
    D.root (C.run p 0) ∧ C.legal 0 (window p 0) (C.run p 0) :=
  Classical.choose_spec (C.start _) p rfl

theorem step (p : Public) (i : ℕ) (h : C.legal i (window p i) (C.run p i)) :
    D.step i (C.run p i) (C.run p (i+1)) ∧
    C.legal (i+1) (window p (i+1)) (C.run p (i+1)) ∧
    Projects (C.even (C.run p i)) (C.even (C.run p (i+1))) i ∧
    Factor (C.even (C.run p i)) (C.even (C.run p (i+1))) i (D.along (C.run p (i+1))) ∧
    ∀ v, address v ≤ i → C.odd (C.run p (i+1)) v = C.odd (C.run p i) v := by
  have e : C.run p (i+1) =
      Classical.choose (C.advance i (C.run p i) (window p (i+1))) := by
    exact congrArg (fun w => Classical.choose
      (C.advance i (C.build i w) (window p (i+1)))) (trim_window p i)
  rw [e]
  exact Classical.choose_spec (C.advance i (C.run p i) _) p rfl h

theorem valid (p : Public) (i : ℕ) : C.legal i (window p i) (C.run p i) := by
  induction i with
  | zero => exact (C.initial p).2
  | succ i ih => exact (C.step p i ih).2.1

theorem preserved (p : Public) (v : List ℕ) (n : ℕ) (h : address v ≤ n) :
    C.odd (C.run p n) v = C.odd (C.run p (address v)) v := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ i hi ih => exact ((C.step p i (C.valid p i)).2.2.2.2 v hi).trans ih

def row (p : Public) (i : ℕ) := C.even (C.run p i)

def forest (p : Public) (v : List ℕ) := C.odd (C.run p (address v)) v

theorem laws (p : Public) : TowerLaws J (fun i => (C.row p i).μ) :=
  all_laws (C.row p) (fun i => C.length p i _ (C.valid p i))
    (fun i => C.countable p i _ (C.valid p i)) (fun i => C.complete p i _ (C.valid p i))
    (fun i => (C.step p i (C.valid p i)).2.2.1)

def tower : StrongTower J (Label Y K) where
  μ x y z := (C.even (C.build y.length (x,y,z))).μ
  laws := by
    intro x y z
    simp only [past_length]
    exact C.laws (x,y,z)

theorem accepted (p : Public) :
    C.tower.accept p.1 p.2.1 p.2.2 ↔ Lifts (fun i => (C.row p i).μ) := by
  simp only [StrongTower.accept,tower,past_length]
  rfl

theorem odd_map (p : Public) (u : Tape) (i : ℕ) :
    Factor (C.forest p (past u (i+1))) (C.forest p (past u (i+2))) i
      ((D.maps (C.run p)).odd (past u (i+2))) := by
  have m := C.move p _ _ (C.valid p (slot u (i+1))) u i rfl
  have le : address (past u (i+1)) ≤ slot u (i+1) := Nat.le_of_lt (slot_lt u i)
  rw [C.preserved p _ _ le] at m
  exact m

theorem odd_member (p : Public) (u : Tape) (i : ℕ) :
    ∀ᶠ w in (C.forest p (past u (i+1))).μ.toFilter, S.atNode p u i w :=
  C.member p (slot u i) _ (C.valid p _) u i rfl

/-- The two descent arguments here are independent of the
well-foundedness of the comparison alphabet. -/
theorem cover [Nonempty Y] (iter : D.Iterable) (p : Public)
    (bad : ¬T.accept p.1 p.2.1 p.2.2) : C.tower.accept p.1 p.2.1 p.2.2 := by
  apply (C.accepted p).mpr
  by_contra fail
  let _ : Nonempty (Label Y K) := ⟨d⟩
  have sound := iter (C.run p) (C.initial p).1 (fun i => (C.step p i (C.valid p i)).1)
  obtain ⟨a,ha⟩ := even_descent (D.maps (C.run p)) (C.row p)
    (C.laws p) (fun i => (C.step p i (C.valid p i)).2.2.2.1) fail
  obtain ⟨b,hb⟩ := odd_descent S (D.maps (C.run p)) p (C.forest p)
    (C.odd_map p) (C.odd_member p) bad
  exact sound a b ha hb

end
end Construction
end Replay.Hom.Comparison
