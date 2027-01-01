module
public import Replay.HostClock
public import Replay.HostTables

@[expose] public section

/-! Realize the delayed clock by tabulation. The test asks whether the
bit on the first track at m agrees with the comparison of a second-track
prefix value to t. The expression is first-order and prefix-causal. -/
set_option autoImplicit false
namespace Replay.Host.Binary
variable {X : Type} [LinearOrder X] {R : Probe X} {B : Binary R}

/-- The comparison is evaluated only at times after the tested prefix. -/
def clockLabel (R : Probe X) (m t : X) (xs : List X) : Prop :=
  m ≤ t ∧
    (R.digit (xs.getD 0 R.ops.base) m = true ↔
      ∃ i, LowValue R m (R.digit (xs.getD 1 R.ops.base)) i ∧ i ≤ t)

theorem clock_causal (m t : X) (xs ys : List X)
    (he : ∀ i j, j ≤ t → R.digit (xs.getD i R.ops.base) j = R.digit (ys.getD i R.ops.base) j) :
    clockLabel R m t xs ↔ clockLabel R m t ys := by
  apply and_congr_right
  intro h
  rw [he 0 m h]
  refine iff_congr Iff.rfl (exists_congr fun i => and_congr ?_ Iff.rfl)
  apply and_congr_right
  intro _
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  rw [he _ _ (le_trans hj.le h)]

theorem clock_form (m : X) {V : Type} [Frame X V] (t : V → X) (xs : List (V → X))
    (ht : B.Term t) (hxs : ∀ g ∈ xs, B.Term g) :
    B.Form (fun z => clockLabel R m (t z) (xs.map (fun g => g z))) := by
  have atSlot := B.getD_term xs hxs
  have lhs := Form.bit true (atSlot 0) (.const m)
  have rhs : B.Form (fun z => ∃ i, LowValue R m
      (R.digit ((xs.map (fun g => g z)).getD 1 R.ops.base)) i ∧ i ≤ t z) := by
    simp only [LowValue,← not_lt]
    exact .ex (.conj (.conj (.lt .top (.power (.const m)))
      (.all (.imp (.lt .top (.const m))
        (.same (.lift .top) (.lift (.lift (atSlot 1))) .top .top))))
      (.neg (.lt (.lift ht) .top)))
  simp only [clockLabel,iff_iff_implies_and_implies]
  apply Form.conj
  · simp only [← not_lt]
    exact .neg (.lt ht (.const m))
  · exact .conj (.imp lhs rhs) (.imp rhs lhs)


namespace Low
variable (ind : B.Induction) (h : R.Laws)

def dbl (R : Probe X) (x : X) := R.ops.plus x x

include ind h

theorem dbl_next (x : X) : dbl R (R.ops.next x) = R.ops.next (R.ops.next (dbl R x)) := by
  have hn : ∀ y, R.ops.plus (R.ops.next x) y = R.ops.next (R.ops.plus x y) := by
    apply ind
    · exact .eq (.add (.const _) .input) (.next (.add (.const _) .input))
    · rw [show R.ops.plus (R.ops.next x) R.ops.base = R.ops.next x from h.basic.add_zero _,
        show R.ops.plus x R.ops.base = x from h.basic.add_zero _]
    · intro y hy
      have p (t) : R.ops.plus t (R.ops.next y) = R.ops.next (R.ops.plus t y) :=
        h.basic.add_next t y
      rw [p,p,hy]
  unfold dbl
  exact (h.basic.add_next _ _).trans (congrArg _ (hn x))

theorem dbl_lt (x y : X) (hxy : x < y) : R.ops.next (dbl R x) < dbl R y := by
  let good := fun y => ∀ x, x < y → R.ops.next (dbl R x) < dbl R y
  have f : B.Form good := by
    unfold good dbl
    apply Form.all
    exact .imp (.lt .top (.lift .input))
      (.lt (.next (.add .top .top)) (.add (.lift .input) (.lift .input)))
  refine ind good f (fun t ht => (not_lt_of_ge (h.basic.least _) ht).elim) ?_ y x hxy
  intro t ht z hz
  rw [dbl_next ind h]
  rcases ((below_next h).mp hz).eq_or_lt with rfl|hlt
  · exact current h _
  · exact lt_trans (ht _ hlt) (lt_trans (current h _) (current h _))

theorem divide (x : X) : ∃ y, x = dbl R y ∨ x = R.ops.next (dbl R y) := by
  let p := fun x => ∃ y, (x ≠ dbl R y → x = R.ops.next (dbl R y))
  have f : B.Form p := by
    unfold p dbl
    apply Form.ex
    exact .imp (.neg (.eq (.lift .input) (.add .top .top)))
      (.eq (.lift .input) (.next (.add .top .top)))
  have step (x) (hx : p x) : p (R.ops.next x) := by
    obtain ⟨y,hy⟩ := hx
    by_cases e : x = dbl R y
    · exact ⟨y,fun _ => congrArg _ e⟩
    · exact ⟨R.ops.next y,fun ne => (ne ((congrArg R.ops.next (hy e)).trans
        (dbl_next ind h y).symm)).elim⟩
  have ez : R.ops.base = dbl R R.ops.base := (h.basic.add_zero _).symm
  obtain ⟨y,hy⟩ := ind p f ⟨R.ops.base,fun e => (e ez).elim⟩ step x
  exact ⟨y,or_iff_not_imp_left.mpr hy⟩


def prepend (R : Probe X) (b : Bool) (x : X) :=
  if b then R.ops.next (dbl R x) else dbl R x

theorem split (x : X) : ∃ b y, x = prepend R b y := by
  obtain ⟨y,e|e⟩ := divide ind h x
  · exact ⟨false,y,e⟩
  · exact ⟨true,y,e⟩

omit ind in
theorem head (b : Bool) (x : X) : R.digit (prepend R b x) R.ops.base = b := by
  cases b
  · exact (h.basic.parity x).1
  · exact (h.basic.parity x).2

omit ind in
theorem tail (b : Bool) (x j : X) :
    R.digit (prepend R b x) (R.ops.next j) = R.digit x j := by
  cases b
  · exact (h.basic.shift x j).1
  · exact (h.basic.shift x j).2

theorem limit (b : Bool) (x m : X) :
    prepend R b x < R.exp (R.ops.next m) ↔ x < R.exp m := by
  have e : R.exp (R.ops.next m) = dbl R (R.exp m) := h.basic.exp_next m
  rw [e]
  constructor
  · intro hx
    by_contra hn
    have gt : dbl R x < dbl R (R.exp m) := by
      cases b
      · exact hx
      · exact lt_trans (current h _) hx
    rcases (le_of_not_gt hn).eq_or_lt with he|hlt
    · exact ne_of_lt gt (congrArg _ he.symm)
    · exact not_lt_of_ge gt.le (lt_trans (current h _) (dbl_lt ind h _ _ hlt))
  · intro hx
    have he := dbl_lt ind h x _ hx
    cases b
    · exact lt_trans (current h _) he
    · exact he

omit ind in
theorem at_zero (x : X) (hx : x < R.exp R.ops.base) : x = R.ops.base := by
  have he : R.exp R.ops.base = R.ops.next R.ops.base := h.basic.exp_zero
  exact le_antisymm ((below_next h).mp (he ▸ hx)) (h.basic.least _)

/-- Truncation is single-valued at nonstandard lengths as well. -/
theorem unique (m : X) :
    ∀ x y, x < R.exp m → y < R.exp m →
      (∀ j, j < m → R.digit x j = R.digit y j) → x = y := by
  revert m
  apply ind
  · apply Form.all
    apply Form.all
    exact .imp (.lt (.lift .top) (.power (.lift (.lift .input))))
      (.imp (.lt .top (.power (.lift (.lift .input))))
        (.imp (.all (.imp (.lt .top (.lift (.lift (.lift .input))))
          (.same (.lift (.lift .top)) (.lift .top) .top .top))) (.eq (.lift .top) .top)))
  · exact fun x y hx hy _ => (at_zero h x hx).trans (at_zero h y hy).symm
  · intro t ih x y hx hy he
    obtain ⟨b,v,rfl⟩ := split ind h x
    obtain ⟨c,w,rfl⟩ := split ind h y
    have bc := he R.ops.base ((below_next h).mpr (h.basic.least _))
    rw [head h,head h] at bc
    have vw : v = w := by
      apply ih _ _ ((limit ind h b _ _).mp hx) ((limit ind h c _ _).mp hy)
      intro j hj
      have h' := he (R.ops.next j) ((below_next h).mpr ((h.basic.next_le _ _).mpr hj))
      rwa [tail h,tail h] at h'
    rw [bc,vw]

theorem total (m : X) : ∀ x, ∃ i, LowValue R m (R.digit x) i := by
  revert m
  apply ind
  · unfold LowValue
    apply Form.all
    apply Form.ex
    exact .conj (.lt .top (.power (.lift (.lift .input))))
      (.all (.imp (.lt .top (.lift (.lift (.lift .input))))
        (.same (.lift .top) (.lift (.lift .top)) .top .top)))
  · exact fun _ => ⟨R.ops.base,lt_of_lt_of_eq (current h _) h.basic.exp_zero.symm,
      fun j hj => (not_lt_of_ge (h.basic.least j) hj).elim⟩
  · intro t ih x
    obtain ⟨b,y,rfl⟩ := split ind h x
    obtain ⟨i,hi,hb⟩ := ih y
    refine ⟨prepend R b i,(limit ind h b i t).mpr hi,?_⟩
    intro j hj
    by_cases e : j = R.ops.base
    · rw [e,head h,head h]
    obtain ⟨v,rfl⟩ := h.basic.pred j e
    change R.digit _ (R.ops.next v) = R.digit _ (R.ops.next v)
    rw [tail h,tail h]
    exact hb _ ((h.basic.next_le _ _).mp ((below_next h).mp hj))

end Low


theorem low_iff (ind : B.Induction) (h : R.Laws) {m i : X}
    {y : X → Bool} (hi : LowValue R m y i) {w : X}
    (he : ∀ j, j < m → R.digit w j = y j) (t : X) :
    (∃ v, LowValue R m (R.digit w) v ∧ v ≤ t) ↔ i ≤ t := by
  constructor
  · rintro ⟨v,hv,hvt⟩
    have e := Low.unique ind h m i v hi.1 hv.1
      fun j hj => (hi.2 j hj).trans ((hv.2 j hj).trans (he j hj)).symm
    exact le_trans e.le hvt
  · exact fun hit => ⟨i,⟨hi.1,fun j hj => (hi.2 _ hj).trans (he _ hj).symm⟩,hit⟩

/-- Sufficient even for nonstandard word lengths. Both totality and
uniqueness of the low-value relation were derived by host induction. -/
theorem test_clock (ind : B.Induction) (h : R.Laws) {m N : X} (hm : m < N)
    {x y : X → Bool} {u v : X} (hx : ∀ j, j < N → R.digit u j = x j)
    (hy : ∀ j, j < N → R.digit v j = y j) :
    (∃ i, LowValue R m y i) ∧
      ∀ i, LowValue R m y i → ∀ zs t, m ≤ t → t < N →
        (clockLabel R m t (u :: v :: zs) ↔ (x m = true ↔ i ≤ t)) := by
  have hv (j) (hj : j < m) := hy j (lt_trans hj hm)
  constructor
  · obtain ⟨i,hi,hb⟩ := Low.total ind h m v
    exact ⟨i,hi,fun j hj => (hb j hj).trans (hv _ hj)⟩
  · intro i hi zs t ht _
    simp only [clockLabel,List.getD_cons_zero,List.getD_cons_succ,
      ht,true_and,hx _ hm,low_iff ind h hi hv t]


/-- The clock is a table in the original launch family, with no extra
oracle for computing the threshold or for knowing a word's value. -/
theorem clock_table (B : Binary R) (ind : B.Induction) (h : R.Laws) (pair : R.Pairing)
    (N : X) (d : ℕ) : B.ClockTable (B.launch ind h N d) N := by
  intro m hm
  obtain ⟨p,hp⟩ := B.launch_table ind h pair N d (clockLabel R m)
    (fun t xs ys _ _ => clock_causal m t xs ys) (fun t xs => clock_form m t xs)
  refine ⟨p,fun a w => ?_⟩
  obtain ⟨_,_,side,v,answer,output⟩ := hp a w
  refine ⟨side,?_⟩
  have eq (j : X) (_ : j < N) : R.digit w j = R.digit w j := rfl
  cases b : R.digit a R.ops.base with
  | false =>
    simp only [b,Bool.false_eq_true,↓reduceIte] at answer output ⊢
    obtain ⟨e,ht⟩ := test_clock ind h hm eq answer
    exact ⟨e,fun i hi zs j hj hn =>
      (output zs j hn).trans (ht i hi _ j hj hn)⟩
  | true =>
    simp only [b,↓reduceIte] at answer output ⊢
    obtain ⟨e,ht⟩ := test_clock ind h hm answer eq
    exact ⟨e,fun i hi zs j hj hn =>
      (output zs j hn).trans (ht i hi _ j hj hn)⟩

/-- One-round unfolding and one initial position are now the only
remaining game-specific inputs to this use of the common-cut theorem. -/
theorem internal_of_launch (B : Binary R) (ind : B.Induction) (h : R.Laws) (pair : R.Pairing)
    (N : X) (d : ℕ) {K : X} (big : h.fuel.Large K)
    (win : Verdict X X) (step : Unfolds (B.launch ind h N d) R.digit N h.fuel win)
    (initial : win K (start K)) : InternalWin (B.launch ind h N d) R.digit R.exp N K :=
  B.internalWin h ind (B.clock_table ind h pair N d) big win step initial

end Replay.Host.Binary
