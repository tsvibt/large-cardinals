module
public import Replay.TowerDescent
public import Replay.Coanalytic

@[expose] public section

/-! A tree for the complement of a weak tower. Its labels are actual
functions, with comparisons made modulo the child measure. We need
only comparisons between immediate neighbours. -/
set_option autoImplicit false
namespace Replay.Hom.Comparison
open Code ClosedGame Filter Descent
variable {I Y K : Type}

abbrev Public := Stream × Stream × List Stream
abbrev Window := List Bool × List Bool × List (List Bool)

def window (p : Public) (n : ℕ) : Window :=
  (past p.1 (n+1),past p.2.1 n,p.2.2.map fun z => past z (n+1))

theorem shorter {p q : Public} {n i : ℕ} (h : window p n = window q n) (le : i ≤ n) :
    window p i = window q i := by
  have e := congrArg (fun w : Window =>
    (w.1.take (i+1),w.2.1.take i,w.2.2.map fun z => z.take (i+1))) h
  simpa only [window,List.map_map,Function.comp_def,past_take _ le,
    past_take _ (Nat.succ_le_succ le)] using e

def withTape (p : Public) (u : Tape) : Input := (p.1,p.2.1,p.2.2,u)

theorem same_input {p q : Public} {u v : Tape} {n : ℕ}
    (h : window p n = window q n) (e : past u (n+1) = past v (n+1)) :
    sameThrough (withTape p u) (withTape q v) n := by
  intro i hi
  have a := shorter h hi
  have b := congrArg (List.take (i+1)) e
  rw [past_take _ (Nat.succ_le_succ hi),past_take _ (Nat.succ_le_succ hi)] at b
  simp only [window,Prod.mk.injEq] at a
  simp only [view,withTape,a.1,a.2.1,a.2.2,b]

/-- A word has a later slot than all its proper prefixes. Gaps cost
nothing. Only finitely many tests are made at any one level. -/
def slot (u : Tape) (k : ℕ) := Ordered.encode (past u (k+1)).reverse

theorem length_slot (u : Tape) (k : ℕ) : k+1 ≤ slot u k := by
  simpa only [slot,List.length_reverse,past_length] using
    Ordered.length_le (past u (k+1)).reverse

theorem slot_lt (u : Tape) (k : ℕ) : slot u k < slot u (k+1) := by
  unfold slot
  rw [snoc u (k+1),List.reverse_append]
  exact Nat.lt_succ_of_le (Nat.right_le_pair _ _)

abbrev Label (Y K : Type) := List Y → K

variable (T : WeakTower I Y) (r : K → K → Prop) (d : Label Y K) (p : Public)

def lower (u : Tape) (k : ℕ) (a b : Label Y K) :=
  ∀ᶠ w in (T.μ (withTape p u) (k+1)).toFilter,
    r (a (w.take (k+2))) (b (w.take (k+1)))

/-- Test a prefix of the new branch. Each coordinate stores one
representative for one finite Baire word. -/
def Test (n : ℕ) (f : List (Label Y K)) : Prop :=
  ∀ u k, slot u (k+1) ≤ n →
    lower T r p u k (f.getD (slot u (k+1)) d) (f.getD (slot u k) d)

theorem test_local {q : Public} {n : ℕ} (h : window p n = window q n)
    (f : List (Label Y K)) : Test T r d p n f ↔ Test T r d q n f := by
  unfold Test
  apply forall_congr'
  intro u
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  have le : k+1 ≤ n := Nat.le_trans (Nat.le_succ _) (Nat.le_trans (length_slot u (k+1)) hk)
  unfold lower
  rw [T.depends _ _ _ (same_input (shorter h le) (rfl : past u (k+2) = _))]

theorem test_tape {u v : Tape} {k : ℕ} (e : past u (k+2) = past v (k+2))
    (f : List (Label Y K)) :
    lower T r p u k (f.getD (slot u (k+1)) d) (f.getD (slot u k) d) ↔
    lower T r p v k (f.getD (slot v (k+1)) d) (f.getD (slot v k) d) := by
  have a := congrArg (List.take (k+1)) e
  rw [past_take _ (Nat.le_succ _),past_take _ (Nat.le_succ _)] at a
  unfold lower slot
  rw [T.depends _ _ _ (same_input (p := p) (q := p) (n := k+1) rfl e),e,a]

def Branch (f : ℕ → Label Y K) := ∀ n, Test T r d p n (past f (n+1))

theorem branch_iff (f : ℕ → Label Y K) :
    Branch T r d p f ↔ ∀ u k, lower T r p u k (f (slot u (k+1))) (f (slot u k)) := by
  have eq (u : Tape) (k n : ℕ) (h : slot u (k+1) ≤ n) :
      (past f (n+1)).getD (slot u (k+1)) d = f (slot u (k+1)) ∧
      (past f (n+1)).getD (slot u k) d = f (slot u k) :=
    ⟨get_past f d (Nat.lt_succ_of_le h),
      get_past f d (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (slot_lt u k) h))⟩
  constructor
  · intro b u k
    have h := b _ u k (Nat.le_refl _)
    obtain ⟨e,a⟩ := eq u k _ (Nat.le_refl _)
    rwa [e,a] at h
  intro b n u k h
  obtain ⟨e,a⟩ := eq u k n h
  rw [e,a]
  exact b u k

/-- One rank comparison per tape prefix rules out every lifted tape. -/
theorem exclude (wf : WellFounded r) {f : ℕ → Label Y K} (b : Branch T r d p f) :
    ¬T.accept p.1 p.2.1 p.2.2 := by
  rintro ⟨u,lift⟩
  let G := fun j (w : List Y) => ∀ k, j = k+1 →
    r (f (slot u (k+1)) (w.take (k+2))) (f (slot u k) (w.take (k+1)))
  have big (j) : ∀ᶠ w in (T.μ (withTape p u) j).toFilter, G j w := by
    cases j with
    | zero => exact Eventually.of_forall fun _ _ e => (Nat.succ_ne_zero _ e.symm).elim
    | succ k =>
      have h := (branch_iff T r d p f).mp b u k
      unfold lower at h
      exact h.mono fun _ hw j e => by rw [← Nat.succ.inj e]; exact hw
  obtain ⟨v,hv⟩ := lift G big
  apply (wellFounded_iff_isEmpty_descending_chain.mp wf).false
  refine ⟨fun i => f (slot u i) (past v (i+1)),fun i => ?_⟩
  have e := hv (i+1) i rfl
  rwa [past_take v (Nat.le_refl _),past_take v (Nat.le_succ _)] at e

/-- A common small target for all ranks on a fixed node type. This
avoids choosing a bound in the class of ordinals. -/
abbrev Tag (A : Type) := {s : A → A → Prop // WellFounded s} × A

def down {A : Type} (a b : Tag A) := a.1 = b.1 ∧ b.1.val a.2 b.2

theorem down_wf (A : Type) : WellFounded (@down A) := by
  constructor
  rintro ⟨s,a⟩
  refine s.property.induction (C := fun b => Acc down (s,b)) a ?_
  intro c ih
  constructor
  rintro ⟨t,b⟩ ⟨e,lt⟩
  change t = s at e
  subst t
  exact ih b lt

noncomputable def label (s : {r : Node Y → Node Y → Prop // WellFounded r}) (i : ℕ) :
    Label Y (Tag (Node Y)) :=
  fun w => (s,((Ordered.decode i).reverse,w))

theorem realize [Nonempty Y] (a : ¬T.accept p.1 p.2.1 p.2.2)
    (base : Label Y (Tag (Node Y))) : ∃ f, Branch T down base p f := by
  obtain ⟨s,wf,h⟩ := (ranked_iff T p.1 p.2.1 p.2.2).mpr a
  refine ⟨label ⟨s,wf⟩,(branch_iff T down base p _).mpr ?_⟩
  intro u k
  unfold lower
  refine (h u k).mono fun w hw => ?_
  simp only [label,slot,Ordered.decode_encode,List.reverse_reverse]
  exact ⟨rfl,hw⟩

theorem tree_iff [Nonempty Y] (base : Label Y (Tag (Node Y))) :
    (∃ f, Branch T down base p f) ↔ ¬T.accept p.1 p.2.1 p.2.2 :=
  ⟨fun ⟨_,h⟩ => exclude T down base p (down_wf _) h,fun h => realize T p h base⟩

end Replay.Hom.Comparison
