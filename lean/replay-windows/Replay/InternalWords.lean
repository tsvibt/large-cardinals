module
public import Replay.Peano
public import Replay.HostRestriction

@[expose] public section

/-! All internal inductions here have displayed first-order formulas.
In particular the play of two strategies at nonstandard times comes
from induction on *existence of prefixes*, without external recursion. -/
set_option autoImplicit false
namespace Replay.Host.Binary
variable {X : Type} [LinearOrder X] {R : Probe X} {B : Binary R}

theorem key_eq (B : Binary R) (x y k : X)
    (he : ∀ j < k, R.digit x j = R.digit y j) : B.key x k = B.key y k :=
  B.unique y k _ (B.range x k).1 (B.range x k).2
    (fun j hj => (B.low _ _ _ hj).trans (he j hj))

theorem below_next (h : R.Laws) {j k : X} :
    j < R.ops.next k ↔ j ≤ k := by
  rw [← not_le,show R.ops.next k ≤ j ↔ k < j from h.basic.next_le k j,not_lt]

theorem current (h : R.Laws) (i : X) : i < R.ops.next i :=
  (below_next h).mpr le_rfl

/-- Least digit of either color up to any host time. -/
theorem least_bit (ind : B.Induction) (h : R.Laws) (v : Bool)
    (w j : X) (hj : R.digit w j = v) :
    ∃ l, l ≤ j ∧ R.digit w l = v ∧ ∀ i, i < l → R.digit w i ≠ v := by
  by_contra he
  let p := fun k : X => ∀ i, i < k → R.digit w i ≠ v
  have form : B.Form p :=
    .all (p := fun i k => i < k → R.digit w i ≠ v)
      (.imp (.lt .top (.lift .input)) (.neg (.bit v (.const w) .top)))
  have aux := ind (fun k => k ≤ R.ops.next j → p k) (by
    simp only [← not_lt]
    exact .imp (.neg (.lt (.const _) .input)) form)
    (fun _ i hi => (not_lt_of_ge (h.basic.least i) hi).elim)
    (by
      intro k ih hk i hi
      have prev := ih (le_trans (current h k).le hk)
      rcases (below_next h).mp hi |>.eq_or_lt with rfl|hlt
      · exact fun e => he ⟨i,(below_next h).mp ((h.basic.next_le _ _).mp hk),e,prev⟩
      · exact prev i hlt)
  exact aux _ le_rfl j (current h j) hj

theorem first_one (ind : B.Induction) (h : R.Laws)
    (w j : X) (hj : R.digit w j = true) :
    ∃ l, l ≤ j ∧ R.digit w l = true ∧ ∀ i, i < l → R.digit w i = false := by
  obtain ⟨l,hl,he,hp⟩ := least_bit ind h true _ _ hj
  exact ⟨l,hl,he,fun i hi => Bool.eq_false_iff.mpr (hp i hi)⟩

theorem written (ind : B.Induction) (h : R.Laws) (f : X → Bool)
    (hf : B.Form (fun k => ∃ w, ∀ j, j < k → R.digit w j = f j))
    (N : X) : ∃ w, ∀ j, j < N → R.digit w j = f j := by
  apply ind _ hf _ _ N
  · exact ⟨R.ops.base,fun i hi => (not_lt_of_ge (h.basic.least i) hi).elim⟩
  · rintro k ⟨w,hw⟩
    obtain ⟨v,hv,he⟩ := B.write w k (f k)
    refine ⟨v,fun j hj => ?_⟩
    rcases (below_next h).mp hj |>.eq_or_lt with rfl|hlt
    · exact hv
    · exact (he _ hlt).trans (hw _ hlt)


/-- Permanent policy evaluated at the first bit after each singleton
question. Exactly the new bit of that policy is copied into the word. -/
theorem diagonal (ind : B.Induction) (h : R.Laws) (a N : X) :
    ∃ w, ∀ j, j < N → R.digit w j = B.move true a (R.exp j) (R.ops.next j) := by
  apply written ind h _ _ N
  exact .ex (p := fun w k => ∀ j, j < k →
    R.digit w j = B.move true a (R.exp j) (R.ops.next j))
    (.all (p := fun j (z : X × X) => j < z.2 → R.digit z.1 j = B.move true a (R.exp j) (R.ops.next j))
      (.imp (.lt .top (.lift (.lift .input)))
        (.same (.lift .top) (.const a) .top (.key (.power .top) (.next .top)))))

theorem answer (ind : B.Induction) (h : R.Laws) (b : Bool) (a x N : X) :
    ∃ w, ∀ j, j < N → R.digit w j = B.move b a x j := by
  apply written ind h _ _ N
  refine .ex (p := fun w k => ∀ j, j < k → R.digit w j = B.move b a x j)
    (.all (p := fun j (z : X × X) => j < z.2 → R.digit z.1 j = B.move b a x j)
      (.imp (.lt .top (.lift (.lift .input)))
        (.same (.lift .top) (.const a) .top (.key (.const x) ?_))))
  cases b
  · exact .next .top
  · exact .top

def RunTo (B : Binary R) (a b k : X) : Prop :=
  ∃ x y : X, ∀ j, j < k →
    R.digit x j = B.move true a y j ∧ R.digit y j = B.move false b x j

theorem run_formula (B : Binary R) (a b : X) : B.Form (B.RunTo a b) := by
  unfold RunTo move
  simp only [Bool.false_eq_true,↓reduceIte]
  apply Form.ex
  apply Form.ex
  apply Form.all
  exact .imp (.lt .top (.lift (.lift (.lift .input))))
    (.conj (.same (.lift (.lift .top)) (.const a) .top (.key (.lift .top) .top))
           (.same (.lift .top) (.const b) .top (.key (.lift (.lift .top)) (.next .top))))

theorem duel (ind : B.Induction) (h : R.Laws) (N a b : X) :
    ∃ x y : X, ∀ j, j < N →
      R.digit x j = B.move true a y j ∧ R.digit y j = B.move false b x j := by
  apply ind _ (run_formula B a b) _ _ N
  · exact ⟨a,b,fun i hi => (not_lt_of_ge (h.basic.least i) hi).elim⟩
  · rintro k ⟨x,y,hxy⟩
    obtain ⟨u,hu,eu⟩ := B.write x k (B.move true a y k)
    obtain ⟨v,hv,ev⟩ := B.write y k (B.move false b u k)
    refine ⟨u,v,fun j hj => ?_⟩
    have le := (below_next h).mp hj
    have ha : B.move true a v j = B.move true a y j :=
      congrArg (R.digit a) (B.key_eq v y j (fun i hi => ev i (lt_of_lt_of_le hi le)))
    rw [ha]
    rcases le.eq_or_lt with rfl|hlt
    · exact ⟨hu,hv⟩
    · have hb : B.move false b u j = B.move false b x j :=
        congrArg (R.digit b) (B.key_eq u x (R.ops.next j)
          (fun i hi => eu i (lt_of_le_of_lt ((below_next h).mp hi) hlt)))
      rw [hb,eu _ hlt,ev _ hlt]
      exact hxy _ hlt

end Replay.Host.Binary
