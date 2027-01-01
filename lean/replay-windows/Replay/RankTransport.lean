module
public import Replay.TowerSupport

@[expose] public section

/-! The ordinal part of a tree of embeddings, restricted to evaluations
of rank functions at distinguished points. The comparison condition on
the tree itself mentions neither points nor measures. -/
set_option autoImplicit false
namespace Replay.Hom.Comparison
open Code ClosedGame Filter Descent

/-- The common target may bound just the ordinals used in a diagram. -/
structure Ranks where
  carrier : Type
  lt : carrier → carrier → Prop
  wf : WellFounded lt

/-- Maps on the even branch and on the forest of nonempty tape words.
The latter are indexed by the word at the child, never its continuation. -/
structure Maps (L : Ranks) where
  even : ℕ → L.carrier → L.carrier
  odd : List ℕ → L.carrier → L.carrier

variable {L : Ranks} {Y I K : Type}

def EvenFall (j : Maps L) (a : ℕ → L.carrier) :=
  ∀ i, L.lt (a (i+1)) (j.even i (a i))

def OddFall (j : Maps L) (b : List ℕ → L.carrier) :=
  ∀ (u : Tape) (i : ℕ), L.lt (b (past u (i+2)))
    (j.odd (past u (i+2)) (b (past u (i+1))))

def Sound (j : Maps L) : Prop := ∀ a b, EvenFall j a → OddFall j b → False

/-- A well-founded branch suffices. Soundness does not require a
prior choice of a well-founded branch. -/
theorem sound_of_branch (j : Maps L)
    (h : (∀ a, ¬EvenFall j a) ∨ ∃ u : Tape, ∀ a : ℕ → L.carrier,
      ¬∀ i, L.lt (a (i+1)) (j.odd (past u (i+2)) (a i))) : Sound j := by
  intro a b e o
  rcases h with h|⟨u,h⟩
  · exact h a e
  exact h (fun i => b (past u (i+1))) (o u)

/-- A seed induces a measure on source words. Evaluate a rank function
on nodes after substituting a function of the source word. -/
structure Point (Y : Type) (L : Ranks) where
  μ : Ultrafilter (List Y)
  value : ∀ r : Node Y → Node Y → Prop, WellFounded r → (List Y → Node Y) → L.carrier
  respects : ∀ (r : Node Y → Node Y → Prop) (wf : WellFounded r) (f g : List Y → Node Y), (∀ᶠ w in μ.toFilter, r (f w) (g w)) →
    L.lt (value r wf f) (value r wf g)

/-- The factor condition is only for functions of the old coordinates.
In the iteration this is the identity obtained by moving the old seed
to the new model. -/
def Factor (a b : Point Y L) (i : ℕ) (j : L.carrier → L.carrier) : Prop :=
  ∀ r wf (f : List Y → Node Y), b.value r wf (fun w => f (w.take (i+1))) = j (a.value r wf f)

def Projects (a b : Point Y L) (i : ℕ) : Prop :=
  ∀ P : List Y → Prop, (∀ᶠ w in a.μ.toFilter, P w) ↔
    (∀ᶠ w in b.μ.toFilter, P (w.take (i+1)))

theorem Point.drop (a b : Point Y L) {i : ℕ} {j : L.carrier → L.carrier}
    (fac : Factor a b i j) {r : Node Y → Node Y → Prop} (wf : WellFounded r)
    (f g : List Y → Node Y)
    (h : ∀ᶠ w in b.μ.toFilter, r (g w) (f (w.take (i+1)))) :
    L.lt (b.value r wf g) (j (a.value r wf f)) := by
  rw [← fac r wf f]
  exact b.respects r wf _ _ h

/-- Only adjacent projections have to be checked. -/
theorem all_laws (a : ℕ → Point Y L)
    (len : ∀ i, ∀ᶠ w in (a i).μ.toFilter, w.length = i+1)
    (cc : ∀ i, Intersects ℕ (a i).μ) (ic : ∀ i, Intersects I (a i).μ)
    (proj : ∀ i, Projects (a i) (a (i+1)) i) :
    TowerLaws I (fun n => (a n).μ) := by
  refine ⟨len,cc,ic,?_⟩
  intro i n le P
  induction n, le using Nat.le_induction with
  | base =>
    constructor
    · intro h
      exact (h.and (len i)).mono fun w hw => by rw [← hw.2,List.take_length]; exact hw.1
    intro h
    exact (h.and (len i)).mono fun w hw => by
      have hh := hw.1
      rwa [← hw.2,List.take_length] at hh
  | succ n le ih =>
    refine ih.trans ((proj n _).trans ?_)
    simp only [List.take_take,Nat.min_eq_left (Nat.succ_le_succ le)]

def node (v : List ℕ) (w : List Y) : Node Y := (v,w)

theorem edge_drop (a b : Point Y L) {i : ℕ} {j : L.carrier → L.carrier}
    (fac : Factor a b i j) {r : Node Y → Node Y → Prop} (wf : WellFounded r)
    (u : Tape) (len : ∀ᶠ w in b.μ.toFilter, w.length = i+2)
    (h : ∀ᶠ w in b.μ.toFilter, r (stage u w (i+1)) (stage u w i)) :
    L.lt (b.value r wf (node (past u (i+2)))) (j (a.value r wf (node (past u (i+1))))) := by
  apply a.drop b fac wf
  refine (h.and len).mono fun w hw => ?_
  have e := hw.1
  unfold stage at e
  rw [show w.take (i+2) = w by rw [← hw.2,List.take_length]] at e
  exact e

/-- A failed lift forces actual ordinal descent. Only the rank
evaluations of one well-founded edge relation are used. -/
theorem even_descent [Nonempty Y] (j : Maps L) (a : ℕ → Point Y L)
    (laws : TowerLaws I (fun n => (a n).μ))
    (fac : ∀ i, Factor (a i) (a (i+1)) i (j.even i))
    (bad : ¬Lifts (fun n => (a n).μ)) : ∃ v, EvenFall j v := by
  let T : WeakTower I Y := ⟨fun _ n => (a n).μ,fun _ => laws,fun _ _ _ _ => rfl⟩
  let x : Stream := fun _ => false
  have no : ¬T.accept x x [] := fun ⟨_,lift⟩ => bad lift
  obtain ⟨r,wf,h⟩ := (ranked_iff T x x []).mpr no
  let u : Tape := fun _ => 0
  exact ⟨fun i => (a i).value r wf (node (past u (i+1))),
    fun i => edge_drop _ _ (fac i) wf u (laws.1 (i+1)) (h u i)⟩

/-- There is one assignment on the entire forest. It suffices that
the odd points lie in the prescribed supports. The odd ultrafilters
need not be the original measures. -/
theorem odd_descent [Nonempty Y] {T : WeakTower I Y} (S : Support T)
    (j : Maps L) (p : Public) (b : List ℕ → Point Y L)
    (fac : ∀ (u : Tape) i, Factor (b (past u (i+1))) (b (past u (i+2))) i
      (j.odd (past u (i+2))))
    (inside : ∀ (u : Tape) i, ∀ᶠ w in (b (past u (i+1))).μ.toFilter, S.atNode p u i w)
    (bad : ¬T.accept p.1 p.2.1 p.2.2) : ∃ v, OddFall j v := by
  have wf := S.no_path p bad
  refine ⟨fun v => (b v).value _ wf (node v),fun u i => ?_⟩
  refine edge_drop _ _ (fac u i) wf u ?_ ?_
  · exact (inside u (i+1)).mono fun _ hw => hw.1
  exact (inside u (i+1)).mono fun w hw => S.falls p u i w hw

end Replay.Hom.Comparison
