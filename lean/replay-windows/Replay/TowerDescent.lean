module
public import Replay.FlipUpper
public import Mathlib.Order.WellFounded

@[expose] public section

/-! Simultaneous descent on the tree of finite pairs. One relation
works for every Baire index. This is the well-founded-relation version
of the comparison of rank functions modulo the level measures. -/
set_option autoImplicit false
namespace Replay.Hom
open Code ClosedGame Filter

variable {I V Y : Type}

theorem constant_nat {μ : Ultrafilter V} (cc : Intersects ℕ μ) (f : V → ℕ) :
    ∃ j, ∀ᶠ w in μ.toFilter, f w = j := by
  by_contra h
  have avoid (j : ℕ) : ∀ᶠ w in μ.toFilter, ¬f w = j :=
    Ultrafilter.eventually_not.mpr (fun hj => h ⟨j,hj⟩)
  obtain ⟨w,hw⟩ := (cc (fun j w => ¬f w = j) avoid).exists
  exact hw (f w) rfl

theorem intersect_tapes {μ : Ultrafilter V} (cc : Intersects ℕ μ) :
    Intersects Tape μ := by
  intro E he
  have pick (w : V) : ∃ x, E x w → ∀ y, E y w := by
    by_cases hw : ∀ y, E y w
    · exact ⟨fun _ => 0,fun _ => hw⟩
    obtain ⟨x,hx⟩ := not_forall.mp hw
    exact ⟨x,fun e => (hx e).elim⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp pick
  obtain ⟨u,hu⟩ := Classical.skolem.mp (fun i => constant_nat cc (fun w => f w i))
  have same : ∀ᶠ w in μ.toFilter, f w = u :=
    (cc (fun i w => f w i = u i) hu).mono fun _ hw => funext hw
  exact (same.and (he u)).mono fun w hw => hf w (by rw [hw.1]; exact hw.2)

namespace Descent

abbrev Node (Y : Type) := List ℕ × List Y
abbrev Tests (Y : Type) := Tape → ℕ → List Y → Prop

def stage (u : Tape) (w : List Y) (n : ℕ) : Node Y :=
  (past u (n+1),w.take (n+1))

/-- For each possible index the child is below the parent almost
everywhere, in a single well-founded relation on the finite pairs. -/
def Ranked (T : WeakTower I Y) : Predicate :=
  fun x y z => ∃ r : Node Y → Node Y → Prop, WellFounded r ∧ ∀ (u : Tape) (n : ℕ),
    ∀ᶠ w in (T.μ (x,y,z,u) (n+1)).toFilter, r (stage u w (n+1)) (stage u w n)

def edge (F : Tests Y) (child parent : Node Y) : Prop :=
  ∃ (u : Tape) (v : ℕ → Y) (n : ℕ),
    child = (past u (n+2),past v (n+2)) ∧ parent = (past u (n+1),past v (n+1)) ∧
    ∀ i, i ≤ n+1 → ∀ a, past a (i+1) = past u (i+1) → F a i (past v (i+1))

/-- The diagonal thread through an overlapping sequence of prefixes. -/
theorem thread {A : Type} (d : A) (f : ℕ → ℕ → A) (l : ℕ → ℕ)
    (hl : ∀ i, l (i+1) = l i + 1)
    (agree : ∀ i, past (f (i+1)) (l i + 2) = past (f i) (l i + 2)) :
    ∃ v : ℕ → A, ∀ i, past v (i+1) = past (f i) (i+1) := by
  have len (i) : i ≤ l i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => rw [hl]; exact Nat.succ_le_succ ih
  refine ⟨fun j => f j j,fun i => past_eq (fun j hj => ?_)⟩
  have up (k : ℕ) (h : j ≤ k) : f j j = f k j := by
    induction k with
    | zero =>
      have e : j = 0 := by omega
      rw [e]
    | succ k ih =>
      by_cases e : j = k+1
      · rw [e]
      have hk : j ≤ k := by omega
      have hjk : j < l k + 2 := by have := len k; omega
      have v := congrArg (fun w : List A => w.getD j d) (agree k)
      rw [get_past _ _ hjk,get_past _ _ hjk] at v
      exact (ih hk).trans v.symm
  exact up i (Nat.le_of_lt_succ hj)

/-- An infinite chain of pairs would meet all the tests for one
index. Testing shorter lengths too handles chains starting late. -/
theorem edge_wf [Nonempty Y] (F : Tests Y)
    (bad : ∀ u, ¬∃ v : ℕ → Y, ∀ i, F u i (past v (i+1))) : WellFounded (edge F) := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨f,h⟩
  change ∀ i, edge F (f (i+1)) (f i) at h
  unfold edge at h
  obtain ⟨u,hu⟩ := Classical.skolem.mp h
  obtain ⟨v,hv⟩ := Classical.skolem.mp hu
  obtain ⟨l,hl⟩ := Classical.skolem.mp hv
  have overlap (i) := (hl (i+1)).2.1.symm.trans (hl i).1
  have inc (i) : l (i+1) = l i + 1 := by
    have e := congrArg (fun p : Node Y => p.1.length) (overlap i)
    simp only [past_length] at e
    omega
  obtain ⟨a,ha⟩ := thread 0 u l inc (fun i => by
    have e := congrArg Prod.fst (overlap i)
    change past (u (i+1)) (l (i+1)+1) = past (u i) (l i+2) at e
    rw [inc] at e
    exact e)
  obtain ⟨b,hb⟩ := thread (Classical.arbitrary Y) v l inc (fun i => by
    have e := congrArg Prod.snd (overlap i)
    change past (v (i+1)) (l (i+1)+1) = past (v i) (l i+2) at e
    rw [inc] at e
    exact e)
  have bound (i) : i ≤ l i + 1 := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => rw [inc]; exact Nat.succ_le_succ ih
  apply bad a
  refine ⟨b,fun i => ?_⟩
  rw [hb]
  exact (hl i).2.2 i (bound i) a (ha i)

theorem realize_list [Nonempty Y] (w : List Y) (n : ℕ) (h : w.length = n) :
    ∃ v : ℕ → Y, w = past v n := by
  subst n
  induction w with
  | nil => exact ⟨fun _ => Classical.arbitrary Y,rfl⟩
  | cons y w ih =>
    obtain ⟨v,hv⟩ := ih
    let u : ℕ → Y
      | 0 => y
      | n+1 => v n
    refine ⟨u,?_⟩
    exact congrArg (List.cons y) hv

variable (T : WeakTower I Y) (x y : Stream) (z : List Stream)

theorem uniform_test (F : Tests Y)
    (big : ∀ u i, ∀ᶠ w in (T.μ (x,y,z,u) i).toFilter, F u i w)
    (u : Tape) (i : ℕ) :
    ∀ᶠ w in (T.μ (x,y,z,u) i).toFilter, ∀ a, past a (i+1) = past u (i+1) → F a i w := by
  refine intersect_tapes ((T.laws (x,y,z,u)).2.1 i)
    (fun a w => past a (i+1) = past u (i+1) → F a i w) ?_
  intro a
  by_cases ha : past a (i+1) = past u (i+1)
  · have ev : sameThrough (x,y,z,a) (x,y,z,u) i := by
      intro j hj
      have e := congrArg (List.take (j+1)) ha
      rw [past_take _ (Nat.succ_le_succ hj),past_take _ (Nat.succ_le_succ hj)] at e
      simp only [view,e]
    rw [← T.depends _ _ i ev]
    exact (big a i).mono fun _ hw _ => hw
  exact Eventually.of_forall fun _ h => (ha h).elim

theorem edge_large [Nonempty Y] (F : Tests Y)
    (big : ∀ u i, ∀ᶠ w in (T.μ (x,y,z,u) i).toFilter, F u i w)
    (u : Tape) (n : ℕ) :
    ∀ᶠ w in (T.μ (x,y,z,u) (n+1)).toFilter,
      edge F (stage u w (n+1)) (stage u w n) := by
  have law := T.laws (x,y,z,u)
  let G := fun (i : ℕ) (w : List Y) =>
    ∀ a, past a (i+1) = past u (i+1) → F a i w
  have all : ∀ᶠ w in (T.μ (x,y,z,u) (n+1)).toFilter,
      ∀ i : Fin (n+2), G i.val (w.take (i.val+1)) :=
    eventually_all.mpr fun i => (law.2.2.2 _ _ (Nat.le_of_lt_succ i.isLt) (G i.val)).mp
      (uniform_test T x y z F big u i.val)
  apply (all.and (law.1 (n+1))).mono
  rintro w ⟨hw,ew⟩
  obtain ⟨v,rfl⟩ := realize_list w (n+2) ew
  refine ⟨u,v,n,?_,?_,?_⟩
  · unfold stage
    rw [past_take _ (Nat.le_refl (n+2))]
  · unfold stage
    rw [past_take _ (Nat.le_succ (n+1))]
  intro i hi
  have h : G i ((past v (n+2)).take (i+1)) := hw ⟨i,Nat.lt_succ_of_le hi⟩
  rwa [past_take _ (Nat.succ_le_succ hi)] at h

theorem ranked_iff [Nonempty Y] : Ranked T x y z ↔ ¬T.accept x y z := by
  constructor
  · rintro ⟨r,wf,h⟩ ⟨u,lift⟩
    let E := fun (j : ℕ) (w : List Y) =>
      ∀ n, j = n+1 → r (stage u w (n+1)) (stage u w n)
    have big (j) : ∀ᶠ w in (T.μ (x,y,z,u) j).toFilter, E j w := by
      cases j with
      | zero => exact Eventually.of_forall fun _ n e => (Nat.succ_ne_zero n e.symm).elim
      | succ j =>
        exact (h u j).mono fun _ hw n e => by rw [← Nat.succ.inj e]; exact hw
    obtain ⟨v,hv⟩ := lift E big
    apply (wellFounded_iff_isEmpty_descending_chain.mp wf).false
    refine ⟨fun i => (past u (i+1),past v (i+1)),fun i => ?_⟩
    have e := hv (i+1) i rfl
    unfold stage at e
    rwa [past_take v (Nat.le_refl (i+2)),past_take v (Nat.le_succ (i+1))] at e
  intro h
  have choose (u : Tape) : ∃ E : ℕ → List Y → Prop,
      (∀ i, ∀ᶠ w in (T.μ (x,y,z,u) i).toFilter, E i w) ∧
      ¬∃ v : ℕ → Y, ∀ i, E i (past v (i+1)) := by
    have fail : ¬Lifts (T.μ (x,y,z,u)) := fun l => h ⟨u,l⟩
    unfold Lifts at fail
    obtain ⟨E,hE⟩ := not_forall.mp fail
    exact ⟨E,not_imp.mp hE⟩
  obtain ⟨F,hF⟩ := Classical.skolem.mp choose
  exact ⟨edge F,edge_wf F (fun u => (hF u).2),edge_large T x y z F (fun u => (hF u).1)⟩

end Descent
end Replay.Hom

namespace Replay.Refutation.Hilbert.W
open Hom Host Arith

/-- The remaining input can be stated entirely as homogeneity of
the comparison predicate. No complementation in this formulation. -/
def RankHomogeneity : Prop :=
  ∀ (D : Type) (R : D → D → Prop), FullRank R → ∀ d, Woodin R d →
    ∀ (Y : Type) [Nonempty Y] (T : WeakTower (Points R d) Y),
      ∀ a, R a d → StrongAt (Points R a) (Descent.Ranked T)

theorem ranked_flip (ms : RankHomogeneity) : AmbientFlip := by
  intro D R M d w Y hY T a ha
  have e : Descent.Ranked T = (fun x y z => ¬T.accept x y z) := by
    funext x y z
    exact propext (Descent.ranked_iff T x y z)
  rw [← e]
  exact ms D R M d w Y T a ha

theorem ranked_upper (ms : RankHomogeneity) (h : FiniteRanks) :
    Q ∧ RW ∧ ∀ ρ, Fm.raw standard standardBinary.key ρ PA.feedback :=
  flip_upper (ranked_flip ms) h

end Replay.Refutation.Hilbert.W
