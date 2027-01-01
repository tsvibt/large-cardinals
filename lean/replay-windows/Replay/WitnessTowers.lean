module
public import Replay.AnalyticCode
public import Replay.ReverseProduct

@[expose] public section

/-! Weak systems are a Baire-indexed family of coherent towers with
a finite dependence condition. Acceptance asks for a single index
whose tower lifts. There is no auxiliary tree or validity guard. -/
set_option autoImplicit false
namespace Replay.Hom
open ClosedGame Filter Code
noncomputable section

variable {Y I : Type} {P : Predicate}

abbrev Input := Stream × Stream × List Stream × Tape
abbrev View := List Bool × List Bool × List (List Bool) × List ℕ

def view (p : Input) (n : ℕ) : View :=
  (past p.1 (n+1),past p.2.1 n,p.2.2.1.map (fun z => past z (n+1)),past p.2.2.2 (n+1))

def sameThrough (p q : Input) (n : ℕ) : Prop :=
  ∀ i, i ≤ n → view p i = view q i

structure WeakTower (I Y : Type) where
  μ : Input → ℕ → Ultrafilter (List Y)
  laws : ∀ p, TowerLaws I (μ p)
  depends : ∀ p q n, sameThrough p q n → μ p n = μ q n

def WeakTower.accept (T : WeakTower I Y) : Predicate :=
  fun x y z => ∃ u, Lifts (T.μ (x,y,z,u))

def WeakAt (I : Type) (P : Predicate) : Prop :=
  ∃ Y : Type, Nonempty Y ∧ ∃ T : WeakTower I Y, P = T.accept

def passes (C : Test) (p : Input) : Prop := C p.1 p.2.1 p.2.2.1 p.2.2.2

def possible (C : Test) (p : Input) (n : ℕ) :=
  ∃ q : Input, passes C q ∧ sameThrough q p n

theorem get_past {A : Type} (u : ℕ → A) (d : A) {i n : ℕ} (h : i < n) :
    (past u n).getD i d = u i := by
  induction n generalizing u i with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simpa only [past,List.getD_cons_succ] using
        ih (fun j => u (j+1)) (i := i) (Nat.lt_of_succ_lt_succ h)

def toWord (k : ℕ) (w : List Bool) : Word k := fun j => w.getD j.val false

theorem toWord_past (x : Stream) (k : ℕ) :
    toWord k (past x (k+1)) = initial x k :=
  funext fun i => get_past x false (Nat.lt_succ_of_lt i.isLt)

theorem visible {p q : Input} {k : ℕ} (e : view p k = view q k) :
    initial p.1 k = initial q.1 k ∧ initial p.2.1 k = initial q.2.1 k ∧
    p.2.2.1.map (fun z => initial z k) = q.2.2.1.map (fun z => initial z k) ∧
    p.2.2.2 k = q.2.2.2 k := by
  simp only [view,Prod.mk.injEq] at e
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [toWord_past] using congrArg (toWord k) e.1
  · funext i
    exact (get_past p.2.1 false i.isLt).symm.trans
      ((congrArg (fun w : List Bool => w.getD i.val false) e.2.1).trans
        (get_past q.2.1 false i.isLt))
  · simpa only [List.map_map,Function.comp_def,toWord_past] using
      congrArg (List.map (toWord k)) e.2.2.1
  exact (get_past p.2.2.2 0 (Nat.lt_succ_self k)).symm.trans
    ((congrArg (fun w : List ℕ => w.getD k 0) e.2.2.2).trans
      (get_past q.2.2.2 0 (Nat.lt_succ_self k)))

theorem possible_iff {C : Test} (hc : Closed C) (p : Input) :
    (∀ n, possible C p n) ↔ passes C p := by
  constructor
  · intro h
    unfold possible at h
    obtain ⟨q,hq⟩ := Classical.skolem.mp h
    have e (k : ℕ) : ∀ᶠ n in atTop, view (q n) k = view p k :=
      (eventually_ge_atTop k).mono fun n hn => (hq n).2 k hn
    exact hc (fun i => (q i).1) (fun i => (q i).2.1) (fun i => (q i).2.2.1)
      (fun i => (q i).2.2.2) p.1 p.2.1 p.2.2.1 p.2.2.2
      (fun k => (e k).mono fun _ he => (visible he).1)
      (fun k => (e k).mono fun _ he => (visible he).2.1)
      (fun k => (e k).mono fun _ he => (visible he).2.2.1)
      (fun k => (e k).mono fun _ he => (visible he).2.2.2)
      (Eventually.of_forall fun n => (hq n).1)
  exact fun hp _ => ⟨p,hp,fun _ _ => rfl⟩

namespace Seed
variable (s : Seed I Y) (b : Y) (C : Test)

open Classical in
def weight (p : Input) (n : ℕ) : Ultrafilter Y :=
  if possible C p n then pure b else s.μ

theorem weight_complete {J : Type} (h : Intersects J s.μ) (p : Input) (n : ℕ) :
    Intersects J (s.weight b C p n) := by
  unfold weight
  split
  · exact fun _ he j => he j
  exact h

def weak : WeakTower I Y where
  μ p n := Reverse.product (s.weight b C p) (n+1)
  laws p := Reverse.laws _ (s.weight_complete b C s.countable p)
    (s.weight_complete b C s.complete p)
  depends := by
    intro p q n e
    apply Reverse.agree
    intro i hi
    have same : possible C p i ↔ possible C q i := by
      have ev (j : ℕ) (hj : j ≤ i) := e j (Nat.le_trans hj (Nat.le_of_lt_succ hi))
      exact ⟨fun ⟨r,h,g⟩ => ⟨r,h,fun j hj => (g j hj).trans (ev j hj)⟩,
        fun ⟨r,h,g⟩ => ⟨r,h,fun j hj => (g j hj).trans (ev j hj).symm⟩⟩
    unfold weight
    by_cases hp : possible C p i
    · rw [ite_eq_left hp,ite_eq_left (same.mp hp)]
    rw [ite_eq_right hp,ite_eq_right (mt same.mpr hp)]

theorem recognizes (hc : Closed C) (p : Input) :
    Lifts ((s.weak b C).μ p) ↔ passes C p := by
  rw [← possible_iff hc]
  constructor
  · intro lift m
    by_contra hm
    have bad (i) (hi : m ≤ i) : s.weight b C p i = s.μ := by
      have h : ¬possible C p i :=
        fun ⟨q,hq,e⟩ => hm ⟨q,hq,fun j hj => e j (Nat.le_trans hj hi)⟩
      simp only [weight,h,↓reduceIte]
    refine Reverse.no_lift (s.weight b C p) s.wf m ?_ lift
    intro n hn
    rw [bad (n+1) (Nat.le_succ_of_le hn),bad n hn]
    exact s.tails
  intro h
  exact Reverse.pure_lift (s.weight b C p) b (fun i => by simp only [weight,h i,↓reduceIte])

include s b in
theorem analytic (h : Analytic P) : WeakAt I P := by
  obtain ⟨T,hT,e⟩ := h
  refine ⟨Y,⟨b⟩,s.weak b T,?_⟩
  funext x y z
  exact propext ((e x y z).trans (exists_congr fun u =>
    (s.recognizes b T hT (x,y,z,u)).symm))

end Seed

/-- The output of a flip is an ordinary coherent tower over the
public tracks. All references to the Baire index have disappeared. -/
structure StrongTower (I Y : Type) where
  μ : List Bool → List Bool → List (List Bool) → Ultrafilter (List Y)
  laws : ∀ (x y : Stream) (z : List Stream), TowerLaws I
    (fun n => μ (past x (n+1)) (past y n) (z.map fun r => past r (n+1)))

namespace StrongTower

variable (T : StrongTower I Y)

def accept : Predicate := fun x y z => Lifts
  (fun n => T.μ (past x (n+1)) (past y n) (z.map fun r => past r (n+1)))

def forget : WeakTower I Y where
  μ p n := T.μ (past p.1 (n+1)) (past p.2.1 n)
    ((p.2.2.1 ++ [Code.read p.2.2.2]).map fun r => past r (n+1))
  laws p := T.laws p.1 p.2.1 (p.2.2.1 ++ [Code.read p.2.2.2])
  depends := by
    intro p q n h
    have e := h n (Nat.le_refl _)
    simp only [view,Prod.mk.injEq] at e
    have er : past (Code.read p.2.2.2) (n+1) = past (Code.read q.2.2.2) (n+1) := by
      exact (past_map (fun k : ℕ => decide (k = 1)) p.2.2.2 (n+1)).symm.trans
        ((congrArg (List.map (fun k : ℕ => decide (k = 1))) e.2.2.2).trans
          (past_map _ q.2.2.2 (n+1)))
    simp only [List.map_append,List.map_cons,List.map_nil,e.1,e.2.1,e.2.2.1,er]

theorem projected : project T.accept = T.forget.accept := by
  funext x y z
  apply propext
  change (∃ r, T.accept x y (z ++ [r])) ↔ ∃ u, T.accept x y (z ++ [Code.read u])
  constructor
  · rintro ⟨r,hr⟩
    exact ⟨write r,by rwa [read_write]⟩
  exact fun ⟨u,hu⟩ => ⟨Code.read u,hu⟩

theorem tree [Nonempty Y] : Represented (fun x y => T.accept x y []) := by
  let μ : Measures Y := fun xs ys => T.μ xs ys []
  exact ⟨Y,inferInstance,tree_of_tower μ (fun x y => (T.laws x y []).2.1)⟩

end StrongTower

def StrongAt (I : Type) (P : Predicate) : Prop :=
  ∃ Y : Type, Nonempty Y ∧ ∃ T : StrongTower I Y, P = T.accept

theorem StrongAt.projected (h : StrongAt I P) : WeakAt I (project P) := by
  obtain ⟨Y,hy,T,rfl⟩ := h
  exact ⟨Y,hy,T.forget,T.projected⟩

theorem StrongAt.tree (h : StrongAt I P) : Represented (fun x y => P x y []) := by
  obtain ⟨Y,hy,T,rfl⟩ := h
  let _ : Nonempty Y := hy
  exact T.tree

end
end Replay.Hom
