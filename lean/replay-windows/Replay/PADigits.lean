module
public import Replay.PACore
public import Replay.HostRestriction
public import Replay.Vocabulary

@[expose] public section

/-! Binary arithmetic from a definable doubling function. At position i
a bit is set exactly when the residue modulo 2^(i+1) lies in its upper
half. Lengths and word positions may be nonstandard. -/
set_option autoImplicit false
namespace Replay.Host.PA.Powers
noncomputable section

variable {X : Type} [CommSemiring X] [LinearOrder X] [IsStrictOrderedRing X] [Discrete X]
  (E : Powers X)

def high (w i : X) : Prop := ∃ r, Rem w (E.exp (i+1)) r ∧ E.exp i ≤ r

def bit (w i : X) : Bool := by
  classical
  exact decide (E.high w i)

def First (w t i : X) : Prop :=
  (i = 0 ∧ ∀ j, j ≤ t → E.bit w j = false) ∨
  (i ≤ t ∧ E.bit w i = true ∧ ∀ j, j < i → E.bit w j = false)

def decode (w t : X) : X := by
  classical
  exact if h : ∃ i, E.First w t i then h.choose else 0

def probe : Probe X where
  ops := ⟨0,fun x => x + 1,(· + ·),(· * ·)⟩
  exp := E.exp
  digit := E.bit
  dec := E.decode

omit [Discrete X] [IsStrictOrderedRing X] in
theorem digit_iff (w i : X) :
    E.probe.digit w i = true ↔ ∃ r, Rem w (E.exp (i+1)) r ∧ E.exp i ≤ r := by
  classical
  exact decide_eq_true_iff

omit [Discrete X] [IsStrictOrderedRing X] in
theorem bit_iff (w i : X) : E.bit w i = true ↔ E.high w i := E.digit_iff w i

theorem bit_rem {w i r : X} (h : Rem w (E.exp (i+1)) r) :
    E.bit w i = true ↔ E.exp i ≤ r := by
  rw [E.bit_iff]
  exact ⟨fun ⟨_,h',hi⟩ => (Rem.unique h' h) ▸ hi,fun hi => ⟨r,h,hi⟩⟩

theorem add_nonneg (a b : X) : a ≤ a + b := by
  simpa only [add_zero] using add_le_add_right (zero_le (a := b)) a

omit [Discrete X] in
theorem lt_step (a : X) : a < a + 1 := lt_add_of_pos_right a zero_lt_one

theorem below_one {a : X} (h : a < 1) : a = 0 := by
  have : a + 1 ≤ 1 := (succ_le _ _).mpr h
  exact le_antisymm ((add_le_add_iff_right (1 : X)).mp (by simpa using this)) zero_le

omit [IsStrictOrderedRing X] in
theorem pred {a : X} (h : a ≠ 0) : ∃ b, b + 1 = a := by
  have h1 : 1 ≤ a := by simpa using (succ_le _ _).mpr (lt_of_le_of_ne zero_le (Ne.symm h))
  obtain ⟨b,hb⟩ := exists_add_of_le h1
  exact ⟨b,(add_comm b 1).trans hb.symm⟩

variable (ind : Induction X)
include ind


theorem dominates (i : X) : i + 1 ≤ E.exp i := by
  have f : Form X (fun i => i + 1 ≤ E.exp i) := by
    have u : Form X (fun i => ∃ t, E.exp i = t ∧ i + 1 ≤ t) :=
      .ex (.conj (E.form (.lift .input) .top) (.le (.add (.lift .input) (.const 1)) .top))
    simpa only [exists_eq_left'] using u
  refine ind _ f (by rw [E.zero,zero_add]) ?_ i
  intro j hj
  rw [E.step]
  have h : 1 ≤ j+1 := by simp
  exact add_le_add hj (h.trans hj)

theorem pos (i : X) : 0 < E.exp i :=
  lt_of_le_of_lt zero_le (lt_of_lt_of_le (lt_step i) (E.dominates ind i))

omit [Discrete X] [IsStrictOrderedRing X] in
theorem exp_add (x y : X) : E.exp (x+y) = E.exp x * E.exp y := by
  have f : Form X (fun i => E.exp (x+i) = E.exp x * E.exp i) := by
    have u : Form X (fun i => ∃ t, E.exp i = t ∧ E.exp (x+i) = E.exp x * t) :=
      .ex (.conj (E.form (.lift .input) .top)
        (E.form (.add (.const x) (.lift .input)) (.mul (.const _) .top)))
    simpa only [exists_eq_left'] using u
  refine ind _ f (by rw [add_zero,E.zero,mul_one]) ?_ y
  intro i hi
  rw [← add_assoc,E.step,E.step,hi,mul_add]

theorem mono : Monotone E.exp := by
  intro x y h
  obtain ⟨t,rfl⟩ := exists_add_of_le h
  have ht : 1 ≤ E.exp t := by simpa using (succ_le _ _).mpr (E.pos ind t)
  rw [E.exp_add ind]
  simpa using mul_le_mul_of_nonneg_left ht (zero_le (a := E.exp x))

theorem twice (x : X) : x+x ≤ E.exp x := by
  by_cases hx : x = 0
  · rw [hx,zero_add]
    exact zero_le
  obtain ⟨y,rfl⟩ := pred hx
  rw [E.step]
  exact add_le_add (E.dominates ind y) (E.dominates ind y)

theorem square (x : X) : x*x ≤ E.exp (E.exp x) := by
  have h := (lt_step x).le.trans (E.dominates ind x)
  have h' : x*x ≤ E.exp x * E.exp x :=
    (mul_le_mul_of_nonneg_left h zero_le).trans (mul_le_mul_of_nonneg_right h zero_le)
  rw [← E.exp_add ind] at h'
  exact h'.trans (E.mono ind (E.twice ind _))


omit ind [Discrete X] [IsStrictOrderedRing X] in
theorem bit_form {V : Type} [Frame X V] {w i : V → X} (hw : Term X w) (hi : Term X i) :
    Form X (fun z => E.bit (w z) (i z) = true) := by
  have u : Form X (fun z => ∃ a, E.exp (i z + 1) = a ∧
      ∃ b, E.exp (i z) = b ∧ ∃ r, Rem (w z) a r ∧ b ≤ r) :=
    .ex (.conj (E.form (.add hi.lift (.const 1)) .top)
      (.ex (.conj (E.form hi.lift.lift .top) (.ex (.conj
        (rem_form hw.lift.lift.lift (.lift (.lift .top)) .top)
        (.le (.lift .top) .top))))))
  simpa only [E.bit_iff,high,exists_eq_left'] using u

omit ind [Discrete X] [IsStrictOrderedRing X] in
theorem off_form {V : Type} [Frame X V] {w i : V → X} (hw : Term X w) (hi : Term X i) :
    Form X (fun z => E.bit (w z) (i z) = false) := by
  simp only [Bool.eq_false_iff,Ne]
  exact .neg (E.bit_form hw hi)

omit ind [Discrete X] [IsStrictOrderedRing X] in
theorem first_form {V : Type} [Frame X V] {w t i : V → X}
    (hw : Term X w) (ht : Term X t) (hi : Term X i) :
    Form X (fun z => E.First (w z) (t z) (i z)) := by
  unfold First
  apply Form.disj
  · exact .conj (.eq hi (.const 0))
      (.all (.imp (.le .top ht.lift) (E.off_form hw.lift .top)))
  · exact .conj (.le hi ht) (.conj (E.bit_form hw hi)
      (.all (.imp (.lt .top hi.lift) (E.off_form hw.lift .top))))

omit ind [Discrete X] [IsStrictOrderedRing X] in
theorem first_unique {w t i j : X} (hi : E.First w t i) (hj : E.First w t j) : i = j := by
  rcases hi with ⟨rfl,h⟩|⟨hi,bi,mi⟩ <;> rcases hj with ⟨rfl,g⟩|⟨hj,bj,mj⟩
  · rfl
  · exact False.elim (Bool.false_ne_true ((h _ hj).symm.trans bj))
  · exact False.elim (Bool.false_ne_true ((g _ hi).symm.trans bi))
  · exact le_antisymm
      (le_of_not_gt fun h => Bool.false_ne_true ((mi _ h).symm.trans bj))
      (le_of_not_gt fun h => Bool.false_ne_true ((mj _ h).symm.trans bi))


omit [IsStrictOrderedRing X] in
theorem first_exists (w t : X) : ∃ i, E.First w t i := by
  have f : Form X (fun k => ∃ i, E.First w k i) :=
    .ex (E.first_form (.const w) (.lift .input) .top)
  refine ind _ f ?_ ?_ t
  · refine ⟨0,?_⟩
    cases e : E.bit w 0 with
    | false =>
      exact .inl ⟨rfl,fun j hj => by rw [le_antisymm hj zero_le,e]⟩
    | true => exact .inr ⟨le_rfl,e,fun j hj => (not_lt_of_ge zero_le hj).elim⟩
  · rintro k ⟨i,⟨_,h⟩|⟨hi,b,m⟩⟩
    · have hk : ∀ j, j < k+1 → E.bit w j = false := by
        intro j hj
        exact h j (le_of_not_gt fun he => not_le_of_gt hj ((succ_le _ _).mpr he))
      cases e : E.bit w (k+1) with
      | false =>
        refine ⟨0,.inl ⟨rfl,fun j hj => ?_⟩⟩
        rcases hj.eq_or_lt with rfl|hl
        · exact e
        exact hk j hl
      | true => exact ⟨_,.inr ⟨le_rfl,e,hk⟩⟩
    exact ⟨i,.inr ⟨hi.trans ((succ_le _ _).mp le_rfl).le,b,m⟩⟩

omit [IsStrictOrderedRing X] in
theorem dec_iff (w t i : X) :
    E.probe.dec w t = i ↔ (i = 0 ∧ ∀ j, j ≤ t → E.probe.digit w j = false) ∨
      (i ≤ t ∧ E.probe.digit w i = true ∧ ∀ j, j < i → E.probe.digit w j = false) := by
  have h := E.first_exists ind w t
  change E.decode w t = i ↔ E.First w t i
  rw [decode,dite_eq_left h]
  exact ⟨fun e => e ▸ h.choose_spec,E.first_unique h.choose_spec⟩


omit ind [Discrete X] in
theorem twice_lt {a b e : X} (he : e ≤ 1) (hlt : a + 1 ≤ b) : a+a+e < b+b := by
  calc
    _ ≤ a+a+1 := add_le_add_right he _
    _ < a+a+1+1 := lt_step _
    _ = a+1+(a+1) := by ac_rfl
    _ ≤ b+b := add_le_add hlt hlt

omit ind in
theorem parity (x : X) : E.bit (x+x) 0 = false ∧ E.bit (x+x+1) 0 = true := by
  have h₀ : Rem (x+x) (E.exp (0+1)) 0 := by
    rw [E.step,E.zero]
    exact ⟨lt_trans zero_lt_one (lt_step _),x,by rw [mul_add,mul_one,add_zero]⟩
  have h₁ : Rem (x+x+1) (E.exp (0+1)) 1 := by
    rw [E.step,E.zero]
    exact ⟨lt_step _,x,by rw [mul_add,mul_one]⟩
  rw [Bool.eq_false_iff,Ne,E.bit_rem h₀,E.bit_rem h₁,E.zero]
  exact ⟨not_le_of_gt zero_lt_one,le_rfl⟩

theorem shift_one (x i e : X) (he : e ≤ 1) :
    E.bit (x+x+e) (i+1) = E.bit x i := by
  obtain ⟨r,hr⟩ := rem_exists ind x (E.pos ind (i+1))
  have hr' : Rem (x+x+e) (E.exp (i+1+1)) (r+r+e) := by
    obtain ⟨lt,q,hq⟩ := hr
    rw [E.step]
    exact ⟨twice_lt he ((succ_le _ _).mpr lt),q,by rw [hq,mul_add]; ac_rfl⟩
  rw [Bool.eq_iff_iff,E.bit_rem hr',E.bit_rem hr,E.step]
  exact ⟨fun h => le_of_not_gt fun h' => not_lt_of_ge h (twice_lt he ((succ_le _ _).mpr h')),
    fun h => (add_le_add h h).trans (add_nonneg _ _)⟩

theorem laws : E.probe.Laws := by
  refine ⟨?_,E.mono ind,?_,?_⟩
  · refine ⟨fun x => ne_of_gt (lt_of_le_of_lt zero_le (lt_step x)),
      fun _ _ => add_right_cancel,fun _ hx => pred hx,add_zero,
      fun x y => (add_assoc x y 1).symm,mul_zero,
      fun x y => show x * (y+1) = x*y+x by rw [mul_add,mul_one],
      fun _ => zero_le,succ_le,?_,E.step,E.parity,?_⟩
    · exact E.zero.trans (zero_add _).symm
    intro x i
    exact ⟨by simpa only [add_zero] using! E.shift_one ind x i 0 zero_le,
      E.shift_one ind x i 1 le_rfl⟩
  · intro x y
    exact (add_le_add (le_max_left x y) (le_max_right x y)).trans
      ((E.twice ind _).trans (E.mono ind ((lt_step _).le.trans (E.dominates ind _))))
  · intro x y
    exact (mul_le_mul_of_nonneg_right (le_max_left x y) zero_le).trans
      ((mul_le_mul_of_nonneg_left (le_max_right x y) zero_le).trans (E.square ind _))


/-- Low residues at the next length are determined by one more bit. -/
theorem lift_rem {x i r : X} (hr : Rem x (E.exp i) r) :
    Rem x (E.exp (i+1)) (if E.bit x i then E.exp i + r else r) := by
  obtain ⟨s,hs⟩ := rem_exists ind x (E.pos ind (i+1))
  simp only [E.bit_rem hs]
  obtain ⟨lt,q,hq⟩ := hs
  rw [E.step] at lt hq
  split
  · rename_i ge
    obtain ⟨t,rfl⟩ := exists_add_of_le ge
    have ht : Rem x (E.exp i) t := by
      refine ⟨(add_lt_add_iff_left _).mp lt,q+q+1,?_⟩
      rw [hq,mul_add,add_mul,add_mul,one_mul]
      ac_rfl
    rw [Rem.unique hr ht]
    exact ⟨by rwa [E.step],q,by rwa [E.step]⟩
  · rename_i ne
    have hs : Rem x (E.exp i) s := ⟨lt_of_not_ge ne,q+q,by rw [hq,mul_add,add_mul]⟩
    rw [Rem.unique hr hs]
    exact ⟨by rwa [E.step],q,by rwa [E.step]⟩

/-- For fixed words, agreement of the low bits implies agreement of
their residues. The induction is restricted to an arithmetic formula. -/
theorem rem_eq {x y k : X} (he : ∀ j, j < k → E.bit x j = E.bit y j)
    {r s : X} (hr : Rem x (E.exp k) r) (hs : Rem y (E.exp k) s) : r = s := by
  let P := fun i => i ≤ k → ∃ a, Rem x (E.exp i) a ∧ Rem y (E.exp i) a
  have hp : Form X P := by
    have f : Form X (fun i => i ≤ k → ∃ b, E.exp i = b ∧ ∃ a, Rem x b a ∧ Rem y b a) :=
      .imp (.le .input (.const k))
        (.ex (.conj (E.form (.lift .input) .top)
          (.ex (.conj (rem_form (.const x) (.lift .top) .top)
                      (rem_form (.const y) (.lift .top) .top)))))
    simpa only [P,exists_eq_left'] using f
  have h0 : P 0 := by
    intro _
    rw [E.zero]
    exact ⟨0,⟨zero_lt_one,x,by simp⟩,⟨zero_lt_one,y,by simp⟩⟩
  have step (i : X) (ih : P i) : P (i+1) := by
    intro hik
    have lt := (succ_le _ _).mp hik
    obtain ⟨a,hx,hy⟩ := ih lt.le
    have hx' := E.lift_rem ind hx
    rw [he i lt] at hx'
    exact ⟨_,hx',E.lift_rem ind hy⟩
  obtain ⟨a,hx,hy⟩ := ind P hp h0 step k le_rfl
  exact (Rem.unique hr hx).trans (Rem.unique hy hs)


/-- Reducing modulo a power changes no digit strictly below its exponent. -/
theorem low {w i r j : X} (hr : Rem w (E.exp i) r) (hj : j < i) :
    E.bit r j = E.bit w j := by
  obtain ⟨u,hu⟩ := rem_exists ind r (E.pos ind (j+1))
  have hw : Rem w (E.exp (j+1)) u := by
    obtain ⟨_,q,hq⟩ := hr
    obtain ⟨lt,p,hp⟩ := hu
    obtain ⟨t,ht⟩ := exists_add_of_le ((succ_le _ _).mpr hj)
    exact ⟨lt,q * E.exp t + p,
      by rw [hq,hp,ht,E.exp_add ind,add_mul]; ac_rfl⟩
  rw [Bool.eq_iff_iff,E.bit_rem hu,E.bit_rem hw]

theorem small_off {x i : X} (hx : x < E.exp i) : E.bit x i = false := by
  have h : Rem x (E.exp (i+1)) x :=
    ⟨hx.trans_le (E.mono ind (lt_step i).le),0,by simp⟩
  rw [Bool.eq_false_iff,Ne,E.bit_rem h]
  exact not_le_of_gt hx

omit ind [Discrete X] [IsStrictOrderedRing X] in
theorem marked {x i : X} (lo : E.exp i ≤ x) (hi : x < E.exp (i+1)) :
    E.bit x i = true :=
  (E.bit_iff x i).mpr ⟨x,⟨hi,0,by simp⟩,lo⟩

theorem single (i j : X) : E.bit (E.exp i) j = true ↔ j = i := by
  constructor
  · intro h
    rcases lt_trichotomy j i with lt|e|gt
    · have hrem : Rem (E.exp i) (E.exp i) 0 := ⟨E.pos ind _,1,by simp⟩
      exact False.elim (Bool.false_ne_true ((E.small_off ind (E.pos ind j)).symm.trans
        ((E.low ind hrem lt).trans h)))
    · exact e
    have hlt : E.exp i < E.exp j := calc
      E.exp i < E.exp i + E.exp i := lt_add_of_pos_right _ (E.pos ind _)
      _ = E.exp (i+1) := (E.step i).symm
      _ ≤ E.exp j := E.mono ind ((succ_le _ _).mpr gt)
    exact False.elim (Bool.false_ne_true ((E.small_off ind hlt).symm.trans h))
  · rintro rfl
    apply E.marked le_rfl
    rw [E.step]
    exact lt_add_of_pos_right _ (E.pos ind _)

def residue (E : Powers X) (ind : Induction X) (w i : X) : X :=
  (rem_exists ind w (E.pos ind i)).choose

theorem residue_spec (w i : X) : Rem w (E.exp i) (E.residue ind w i) :=
  (rem_exists ind w (E.pos ind i)).choose_spec

theorem write (w i : X) (b : Bool) :
    ∃ v, E.bit v i = b ∧ ∀ j, j < i → E.bit v j = E.bit w j := by
  obtain ⟨r,hr⟩ := rem_exists ind w (E.pos ind i)
  cases b with
  | false => exact ⟨r,E.small_off ind hr.1,fun _ => E.low ind hr⟩
  | true =>
    have hr' : Rem (E.exp i + r) (E.exp i) r := ⟨hr.1,1,by rw [one_mul]⟩
    exact ⟨E.exp i + r,E.marked (add_nonneg _ _) (by rw [E.step]; exact add_lt_add_right hr.1 _),
      fun _ hj => (E.low ind hr' hj).symm.trans (E.low ind hr hj)⟩


/-- Prefix keys store the low residue with one new leading marker. -/
def binary (E : Powers X) (ind : Induction X) : Binary E.probe where
  key w k := E.exp k + E.residue ind w k
  zero j := E.small_off ind (E.pos ind j)
  single := E.single ind
  range w k := by
    change _ ∧ E.exp k + E.residue ind w k < E.exp (k + 1)
    rw [E.step]
    exact ⟨add_nonneg _ _,add_lt_add_right (E.residue_spec ind w k).1 _⟩
  low w k j hj := by
    have hw := E.residue_spec ind w k
    have hr : Rem (E.exp k + E.residue ind w k) (E.exp k) (E.residue ind w k) :=
      ⟨hw.1,1,by rw [one_mul]⟩
    exact (E.low ind hr hj).symm.trans (E.low ind hw hj)
  unique w k x lo hi e := by
    change E.exp k ≤ x at lo
    change x < E.exp (k+1) at hi
    obtain ⟨r,rfl⟩ := exists_add_of_le lo
    rw [E.step] at hi
    have hr : Rem (E.exp k + r) (E.exp k) r :=
      ⟨(add_lt_add_iff_left _).mp hi,1,by rw [one_mul]⟩
    exact congrArg (E.exp k + ·) (E.rem_eq ind e hr (E.residue_spec ind w k))
  write := E.write ind
  decode w t h := (E.dec_iff ind w t 0).mpr (.inl ⟨rfl,h⟩)
  first w t i hi b m := (E.dec_iff ind w t i).mpr (.inr ⟨hi,b,m⟩)

theorem key_iff (w i y : X) : (E.binary ind).key w i = y ↔
    ∃ r, Rem w (E.exp i) r ∧ y = E.exp i + r := by
  constructor
  · exact fun h => ⟨_,E.residue_spec ind w i,h.symm⟩
  rintro ⟨r,hr,rfl⟩
  exact congrArg (E.exp i + ·) (Rem.unique (E.residue_spec ind w i) hr)

end
end Replay.Host.PA.Powers
