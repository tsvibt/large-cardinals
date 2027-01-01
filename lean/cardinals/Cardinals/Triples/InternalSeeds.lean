module

public import Cardinals.Triples.InternalChains
public import Cardinals.Triples.Fresh

/-!
# Internal seed construction from F

The auxiliary rows are used one at a time, by induction on the position
inside the PA model. At position i the accumulated word sends the current
upper reserve mark weakly below the original upper mark. The next two
marks, in descending order, pay for one more position.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal
open IsMapping Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {g e s h n l i j k S U W B C m u a : V} {t : Valid false g e s} {A : Labels s}

def reserve (a h i : V) := a + 3 + 2 * (h-i)

theorem reserve_step (a : V) (ih : i < h) :
    reserve a h i = reserve a h (i+1) + 1 + 1 := by
  obtain ⟨k,rfl⟩ := le_iff_exists_add.mp (lt_iff_succ_le.mp ih)
  unfold reserve
  rw [add_tsub_cancel_left, add_assoc i 1 k, add_tsub_cancel_left, mul_add, mul_one,
    add_comm 2, ← add_assoc, show (2 : V) = 1+1 by norm_num]
  simp only [add_assoc]

theorem reserve_le (a h i : V) : reserve a h i ≤ reserve a h 0 := by
  unfold reserve
  rw [tsub_zero]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (tsub_le_self) zero_le) _

theorem reserve_base (a h i : V) : a+3 ≤ reserve a h i := le_self_add

instance sub_arith : ℒₒᵣ-function₂[V] (· - ·) :=
  FFL.FirstOrder.Defined.to_definable ⟨sub_defined.df⟩

instance reserve_arith (a h : V) : ℒₒᵣ-function₁ (reserve a h) := by
  unfold reserve
  apply DefinableFunction₂.comp (F := (· + ·))
  · infer_instance
  apply DefinableFunction₂.comp (F := (· * ·))
  · infer_instance
  apply DefinableFunction₂.comp (F := (· - ·)) <;> infer_instance

/-- A stage carries just one word and the array of current output labels.
Earlier witnesses are retained as existential statements at each position. -/
def Stage (t : Valid false g e s) (S a h : V) (A : Labels s) (i : V) : Prop :=
  ∃ n w, ∃ p : ValidWord s w n, t.table.Fix (act t p) (point t S a) ∧
    t.table.le (act t p (point t S (reserve a h i))) (point t S (reserve a h 0)) ∧
      ∃ U, Shift t h (act t p A) S U ∧ ∀ j < i, Position t S U j (j+1)

theorem stage_arith (t : Valid false g e s) (S a h : V) (A : Labels s) :
    ℒₒᵣ-predicate (Stage t S a h A) := by
  have d : ℒₒᵣ-predicate[V] (fun i => ∃ n w, ValidWord s w n ∧
      (∀ j < n, cmp false g e (coord t S a) (zget w j)) ∧
      cmp false g e (run n g w (coord t S (reserve a h i))) (coord t S (reserve a h 0)) ∧
      ∃ U, Shift t h (run n g w A) S U ∧ ∀ j < i, Position t S U j (j+1)) := by
    apply Definable.exs
    apply Definable.exs
    apply Definable.and
    · apply DefinableRel₃.comp (P := ValidWord) <;> infer_instance
    apply Definable.and
    · apply Definable.all
      apply Definable.imp
      · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
      apply DefinableRel₄.comp (P := cmp false)
      · infer_instance
      · infer_instance
      · infer_instance
      · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    apply Definable.and
    · apply DefinableRel₄.comp (P := cmp false)
      · infer_instance
      · infer_instance
      · apply DefinableFunction₄.comp (F := run)
        · infer_instance
        · infer_instance
        · infer_instance
        apply DefinableFunction₂.comp (F := coord t)
        · infer_instance
        apply DefinableFunction₁.comp (F := reserve a h)
        infer_instance
      · infer_instance
    apply Definable.exs
    apply Definable.and
    · apply DefinableRel₄.comp (P := Shift t)
      · infer_instance
      · apply DefinableFunction₄.comp (F := run) <;> infer_instance
      · infer_instance
      · infer_instance
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    apply DefinableRel₄.comp (P := Position t)
    · infer_instance
    · infer_instance
    · infer_instance
    · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  refine d.of_iff ?_
  intro v
  constructor
  · rintro ⟨n,w,p,fix,cap,rest⟩
    exact ⟨n,w,p,(act_fix_iff t p (point t S a)).mp fix,
      (t.rep.le (act t p (point t S (reserve a h v))) (point t S (reserve a h 0))).mpr cap,
      rest⟩
  · rintro ⟨n,w,p,high,cap,rest⟩
    exact ⟨n,w,p,act_fix t p high,
      (t.rep.le (act t p (point t S (reserve a h v))) (point t S (reserve a h 0))).mp cap,
      rest⟩

theorem Position.change_target (p : Position t S U i j) (ij : i ≤ j)
    (ties : ∀ k ≤ j, t.table.tie (point t U k) (point t W k)) : Position t S W i j := by
  obtain ⟨n,w,r,f,eq,cap⟩ := p
  exact ⟨n,w,r,f,fun k ki => t.table.tie_trans (eq k ki) (ties k (ki.trans ij)),
    t.table.le_trans ((act_end t r).le (ties i ij).2) (t.table.le_trans cap (ties j le_rfl).1)⟩

theorem Column.shift (c : Column t h S) (x : Labels s) :
    ∃ U, Shift t h x S U := by
  obtain ⟨u,w,eq⟩ := single t x
  obtain ⟨U,f⟩ := c.exists_image w
  exact ⟨U,Shift.of_image w eq f⟩

theorem Shift.column {x : Labels s} (b : Shift t h x S U) (c : Column t h S)
    (live : t.table.op x (point t S h) ≠ t.table.e) : Column t h U := by
  obtain ⟨u,w,eq⟩ := single t x
  exact c.image w (b.as_image w eq) (by rwa [eq])

/-- All parts of this setup are obtained from the marked triples. No array
of auxiliary rows has to be chosen before the induction. -/
structure Setup (t : Valid false g e s) (S a h : V) (A : Labels s) : Prop where
  gap : h < a
  col : Column t (reserve a h 0) S
  first : t.table.three A (point t S 0) (point t S a) (point t S (a+2))
  live : t.table.live A (point t S (a+2)) (point t S (a+3))
  aux : ∀ i < h, ∃ R : Labels s,
    t.table.tie R (t.table.op A (point t S (i+1))) ∧
    t.table.tie (t.table.op R R) (point t S (reserve a h (i+1)+1)) ∧
    t.table.lt (t.table.op R (point t S (reserve a h (i+1)+1))) (point t S (reserve a h i))

namespace Setup
variable (p : Setup t S a h A)
include p

omit p in
theorem bound (a h : V) : a ≤ reserve a h 0 := le_trans le_self_add (reserve_base a h 0)

theorem source : Column t h S := p.col.truncate (p.gap.le.trans (bound a h))

theorem through (ih : i ≤ h) : t.table.lt (point t S i) (point t S a) :=
  p.col.strict (lt_of_le_of_lt ih p.gap) (bound a h)

theorem visible : point t S (a+2) ≠ t.table.e :=
  (p.col.truncate ((by rw [show (3 : V) = 2+1 by norm_num, ← add_assoc]; exact (lt_add_one _).le : a+2 ≤ a+3).trans
    (reserve_base a h 0))).visible

theorem below (ih : i ≤ h) :
    t.table.lt (t.table.op A (point t S i)) (point t S (a+2)) := by
  have h' := t.table.lt_of_lt_of_le (p.through ih) p.first.2.1.2
  exact t.table.lt_of_lt_of_le
    ((t.table.left_end A).strict h' (t.table.tie_ne p.first.2.2 p.visible)) p.first.2.2.1

omit p in
theorem step {x : Labels s} (w : ValidWord s u m)
    (fix : t.table.Fix (act t w) (point t S a)) (hx : t.table.lt x (point t S a)) :
    t.table.tie (t.table.op (act t w A) x) (act t w (t.table.op A x)) := by
  rw [(act_end t w).map_op]
  exact (t.table.left_end _).tie (t.table.tie_symm (fix x hx))

omit p in
theorem twice {x : Labels s} (w : ValidWord s u m)
    (fix : t.table.Fix (act t w) (point t S a)) (hx : t.table.lt x (point t S a)) :
    t.table.tie (t.table.op (act t w A) (t.table.op (act t w A) x))
      (act t w (t.table.op A (t.table.op A x))) := by
  rw [(act_end t w).map_op]
  exact (t.table.left_end _).tie (step w fix hx)

theorem head (w : ValidWord s u m) (fix : t.table.Fix (act t w) (point t S a)) :
    t.table.tie (act t w A) (point t S 0) :=
  t.table.tie_trans (fix A (t.table.lt_of_le_of_lt p.first.1.1 (p.through zero_le))) p.first.1

theorem initial : Stage t S a h A 0 := by
  obtain ⟨u,w,eq⟩ := empty t
  obtain ⟨U,f⟩ := p.source.shift (act t w A)
  refine ⟨0,u,w,?_,?_,U,f,by simp⟩
  · rw [eq]
    exact fun _ _ => t.table.tie_refl _
  · rw [eq]
    exact t.table.le_refl _

theorem advance (ih : i < h) (st : Stage t S a h A i) : Stage t S a h A (i+1) := by
  obtain ⟨n,w,f,fix,cap,U,im,old⟩ := st
  obtain ⟨R,start,hit,lim⟩ := p.aux i ih
  have succ := lt_iff_succ_le.mp ih
  have earlier (k) (ki : k ≤ i) : t.table.lt (t.table.op A (point t S k)) R :=
    t.table.lt_of_lt_of_le ((t.table.left_end A).strict
      (p.source.strict (le_iff_lt_succ.mp ki) succ) (t.table.ne_of_lt (p.below succ))) start.2
  have above := t.table.lt_of_le_of_lt (t.table.three_steps p.first).1.2 (earlier 0 zero_le)
  obtain ⟨u,r,er⟩ := single t R
  obtain ⟨v,d,ed⟩ := comp t r f
  rw [er] at ed
  have next : t.table.Fix (act t d) (point t S a) := by
    rw [ed]
    exact fix.comp (t.table.left_fix (t.table.le_of_lt above))
  have mid := lt_add_one (reserve a h (i+1))
  have endlt : reserve a h (i+1)+1 < reserve a h i := by
    rw [reserve_step a ih]
    exact lt_add_one _
  have mtop := endlt.le.trans (reserve_le a h i)
  have mlt := p.col.strict mid mtop
  have less := p.col.strict endlt (reserve_le a h i)
  have nextcap : t.table.le (act t d (point t S (reserve a h (i+1))))
      (point t S (reserve a h 0)) := by
    rw [ed,Function.comp_apply]
    exact t.table.le_trans ((act_end t f).le (t.table.le_trans
      ((t.table.left_end R).le (t.table.le_of_lt mlt)) (t.table.le_of_lt lim))) cap
  obtain ⟨W,out⟩ := p.source.shift (act t d A)
  have stable (k) (ki : k ≤ i) : t.table.tie (point t U k) (point t W k) := by
    have kh := ki.trans ih.le
    rw [im.read kh,out.read kh]
    apply t.table.tie_trans (step f fix (p.through kh))
    apply t.table.tie_symm
    apply t.table.tie_trans (step d next (p.through kh))
    rw [ed,Function.comp_apply]
    exact (act_end t f).tie (t.table.fix_below (earlier k ki))
  refine ⟨_,v,d,next,nextcap,W,out,?_⟩
  intro j hj
  rcases (lt_succ_iff_le.mp hj).lt_or_eq with lt | he
  · exact (old j lt).change_target (lt_add_one j).le
      (fun k hk => stable k (hk.trans (lt_iff_succ_le.mp lt)))
  subst j
  obtain ⟨z,y,ey⟩ := single t (act t f A)
  refine ⟨1,z,y,?_,?_,?_⟩
  · rw [ey]
    exact t.table.left_fix (p.head f fix).2
  · intro k ki
    rw [ey,← im.read (ki.trans ih.le)]
    exact stable k ki
  have nextcoord : t.table.tie (act t f (point t S (reserve a h (i+1)+1))) (point t W (i+1)) := by
    rw [out.read succ]
    apply t.table.tie_symm
    apply t.table.tie_trans (step d next (p.through succ))
    rw [ed,Function.comp_apply]
    exact (act_end t f).tie (t.table.tie_trans
      ((t.table.left_end R).tie (t.table.tie_symm start)) hit)
  have vis := t.table.tie_ne_of_le
    (t.table.le_trans ((act_end t f).le (t.table.le_of_lt less)) cap) p.col.visible
  have lo := t.table.live_twice p.first p.live p.visible (p.through ih.le)
  have dm := p.col.strict (lt_of_le_of_lt (reserve_base a h (i+1)) mid) mtop
  have hi := (act_end t f).strict (t.table.lt_trans lo dm) vis
  have eq := t.table.tie_symm (stable _ le_rfl)
  rw [im.read ih.le] at eq
  rw [ey]
  exact t.table.le_trans ((t.table.left_end _).le eq.1)
    (t.table.le_trans (twice f fix (p.through ih.le)).1
      (t.table.le_trans (t.table.le_of_lt hi) nextcoord.1))

theorem stages : ∀ i ≤ h, Stage t S a h A i := by
  refine Descent.induction ?_ (fun _ => p.initial) ?_
  · apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    exact stage_arith t S a h A
  intro i ih step
  have lt := lt_iff_succ_le.mpr step
  exact p.advance lt (ih lt.le)

theorem fresh :
    ∃ (x : Labels s) (U : V), t.table.tie x (point t S 0) ∧ Shift t h x S U ∧ Edge t h S U ∧
      ∀ y, t.table.lt y (point t S a) →
        t.table.lt (t.table.op x (t.table.op x y)) (point t S (reserve a h 0)) := by
  obtain ⟨m,u,w,fix,cap,U,im,positions⟩ := p.stages h le_rfl
  have second (y) (hy : t.table.lt y (point t S a)) :
      t.table.lt (t.table.op (act t w A) (t.table.op (act t w A) y)) (point t S (reserve a h 0)) := by
    have lo := t.table.live_twice p.first p.live p.visible hy
    rw [show reserve a h h = a+3 by simp [reserve]] at cap
    have hi := (act_end t w).strict lo (t.table.tie_ne_of_le cap p.col.visible)
    exact t.table.lt_of_le_of_lt (twice w fix hy).1 (t.table.lt_of_lt_of_le hi cap)
  have target := im.column p.source (t.table.ne_of_lt
    (t.table.lt_of_le_of_lt (t.table.extensive _ _) (second _ (p.through le_rfl))))
  refine ⟨_,U,p.head w fix,im,⟨p.source,target,?_,?_⟩,second⟩
  · rw [im.read zero_le]
    exact t.table.lt_of_lt_of_le (p.through le_rfl)
      (t.table.le_trans (t.table.three_steps p.first).1.2
        (t.table.le_trans (extensive t w _) (step w fix (p.through zero_le)).2))
  · intro i j ij jh
    obtain ⟨n,z,f,fp,eq,b⟩ := positions i (ij.trans_le jh)
    exact ⟨n,z,f,fp,eq,t.table.le_trans b (target.mono (lt_iff_succ_le.mp ij) jh)⟩

end Setup

/-- Marked F rows in the total coordinate notation. -/
theorem marked_F (d : Data false g e s S n) :
    d.1.table.IsF (fun i : Idx n => point d.1 S i) :=
  (d.1.rep.data (p := fun i : Idx n => point d.1 S i) (m := S)
    (fun i => (point_val d.1 (d.2.1.1 i i.property).1).symm)).mp d

theorem marked_column (d : Data false g e s S n) (ih : i < n) : Column d.1 i S where
  strict j k jk ki := (marked_F d).1.2 ⟨j,jk.trans (lt_of_le_of_lt ki ih)⟩
    ⟨k,lt_of_le_of_lt ki ih⟩ jk
  visible := (d.1.table.lt_e_iff _).mp ((marked_F d).1.1 ⟨i,ih⟩)

theorem marked_triple (d : Data false g e s S n) (ij : i < j) (jk : j < k) (kn : k < n) :
    ∃ A, d.1.table.three A (point d.1 S i) (point d.1 S j) (point d.1 S k) :=
  (marked_F d).2.1 ⟨i,ij.trans (jk.trans kn)⟩ ⟨j,jk.trans kn⟩ ⟨k,kn⟩ ij jk

theorem marked_setup (d : Data false g e s S n) (gap : h < a) (enough : reserve a h 0 < n) :
    ∃ A, Setup d.1 S a h A := by
  have pos : 0 < a := lt_of_le_of_lt zero_le gap
  have bt := lt_add_one a
  have tc : a+1 < a+2 := by
    rw [show (2 : V) = 1+1 by norm_num, ← add_assoc]
    exact lt_add_one _
  have cd : a+2 < a+3 := by
    rw [show (3 : V) = 2+1 by norm_num, ← add_assoc]
    exact lt_add_one _
  have dn := lt_of_le_of_lt (reserve_base a h 0) enough
  have bc := bt.trans tc
  obtain ⟨A,ha,live⟩ := (marked_F d).2.2 ⟨0,pos.trans (bc.trans (cd.trans dn))⟩
    ⟨a,bc.trans (cd.trans dn)⟩ ⟨a+2,cd.trans dn⟩ ⟨a+3,dn⟩ pos bc cd
  have col := marked_column d enough
  refine ⟨A,gap,col,ha,live,?_⟩
  intro i ih
  have sb := lt_of_le_of_lt (lt_iff_succ_le.mp ih) gap
  have dm := lt_of_le_of_lt (reserve_base a h (i+1)) (lt_add_one _)
  have mn : reserve a h (i+1)+1 < reserve a h i := by
    rw [reserve_step a ih]
    exact lt_add_one _
  have top := reserve_le a h i
  obtain ⟨Z,hz⟩ := marked_triple d sb bt (tc.trans (cd.trans dn))
  obtain ⟨Y,hy⟩ := marked_triple d (cd.trans dm) mn (lt_of_le_of_lt top enough)
  exact ⟨_,d.1.table.auxiliary_row ha live hz hy (col.strict sb (Setup.bound a h))
    (col.strict tc (cd.le.trans (reserve_base a h 0))) (col.strict cd (reserve_base a h 0))
    (col.strict dm (mn.le.trans top)) (col.truncate top).visible⟩

def lastMark (h l : V) := h + l * (2*h+4)

theorem lastMark_step (h l : V) :
    reserve (lastMark h l+1) h 0 = lastMark h (l+1) := by
  unfold reserve lastMark
  rw [tsub_zero, add_mul, one_mul]
  rw [add_assoc _ 1 3, show (1 : V)+3 = 4 by norm_num, add_assoc _ 4 _,
    add_comm 4 _, add_assoc h]

theorem lastMark_lt (h l : V) : lastMark h l < lastMark h (l+1) := by
  rw [← lastMark_step]
  exact lt_of_lt_of_le (lt_add_one _) (Setup.bound _ _)

theorem allocate (d : Data false g e s S n) (enough : lastMark h (l+1) < n)
    {y : Labels s} (bound : d.1.table.le y (point d.1 S (lastMark h l))) :
    ∃ (x : Labels s) (U : V), d.1.table.tie x (point d.1 S 0) ∧
      Shift d.1 h x S U ∧ Edge d.1 h S U ∧
      d.1.table.lt (d.1.table.op x (d.1.table.op x y)) (point d.1 S (lastMark h (l+1))) := by
  rw [← lastMark_step] at enough ⊢
  have gap : h < lastMark h l+1 := le_iff_lt_succ.mp le_self_add
  obtain ⟨A,p⟩ := marked_setup d gap enough
  obtain ⟨x,U,tie,f,b,lim⟩ := p.fresh
  exact ⟨x,U,tie,f,b,lim y (d.1.table.lt_of_le_of_lt bound
    (p.col.strict (lt_add_one _) (Setup.bound _ _)))⟩

instance lastMark_arith (h : V) : ℒₒᵣ-function₁ (lastMark h) := by
  unfold lastMark
  apply DefinableFunction₂.comp (F := (· + ·))
  · infer_instance
  apply DefinableFunction₂.comp (F := (· * ·)) <;> infer_instance

theorem Edge.change_target (b : Edge t h S U) (c : Column t h W)
    (ties : ∀ i ≤ h, t.table.tie (point t U i) (point t W i)) : Edge t h S W where
  source := b.source
  target := c
  gap := t.table.lt_of_lt_of_le b.gap (ties 0 zero_le).1
  at_pos _ _ ij jh := (b.at_pos ij jh).change_target ij.le (fun k kj => ties k (kj.trans jh))

theorem Edge.same_image {x : Labels s} (b : Edge t h S U) (f : Shift t h x S U)
    (d : Shift t h x S W) : Edge t h S W := by
  have live : t.table.op x (point t S h) ≠ t.table.e := by
    rw [← f.read le_rfl]
    exact b.target.visible
  apply b.change_target (d.column b.source live)
  intro i ih
  rw [d.read ih, f.read ih]
  exact t.table.tie_refl _

/-- An internal chain of length l fits in the indicated mark budget. -/
theorem seed_chain (d : Data false g e s S n) (h : V) :
    ∀ l, lastMark h l < n → ∃ W, Chain d.1 h l S W ∧
      d.1.table.le (point d.1 W h) (point d.1 S (lastMark h l)) := by
  have ar : ℒₒᵣ-predicate[V] (fun l => lastMark h l < n → ∃ W, Chain d.1 h l S W ∧
      cmp false g e (coord d.1 W h) (coord d.1 S (lastMark h l))) := by
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·))
      · apply DefinableFunction₁.comp (F := lastMark h); infer_instance
      · infer_instance
    apply Definable.exs
    apply Definable.and
    · apply DefinableRel₄.comp (P := Chain d.1) <;> infer_instance
    apply DefinableRel₄.comp (P := cmp false)
    · infer_instance
    · infer_instance
    · apply DefinableFunction₂.comp (F := coord d.1) <;> infer_instance
    · apply DefinableFunction₂.comp (F := coord d.1)
      · infer_instance
      apply DefinableFunction₁.comp (F := lastMark h)
      infer_instance
  refine Descent.induction ?_ ?_ ?_
  · exact ar.of_iff fun _ => by simp only [coord, d.1.rep.le]
  · intro enough
    rw [show lastMark h 0 = h by simp [lastMark]] at enough ⊢
    exact ⟨S,.nil (marked_column d enough),d.1.table.le_refl _⟩
  intro l ih enough
  obtain ⟨W,chain,cap⟩ := ih ((lastMark_lt h l).trans enough)
  obtain ⟨x,U,_,f,b,lim⟩ := allocate d enough cap
  have bound := d.1.table.lt_of_le_of_lt (d.1.table.extensive _ _) lim
  obtain ⟨u,w,eq⟩ := single d.1 x
  rw [← eq] at bound
  obtain ⟨S',W',next,r,z⟩ := chain.image w (d.1.table.ne_of_lt bound)
  have fresh := b.same_image f (Shift.of_image w eq r)
  rw [← z h le_rfl] at bound
  exact ⟨W', .cons fresh next,d.1.table.le_of_lt bound⟩

theorem seed_pair (d : Data false g e s S n) (enough : lastMark h (l+1+1+1) < n) :
    ∃ S' x U W, Edge d.1 h S S' ∧ Pair d.1 h l S' x U W ∧
      d.1.table.lt (point d.1 W h) (point d.1 S (lastMark h (l+1+1+1))) := by
  have prev := (lastMark_lt h (l+1+1)).trans enough
  obtain ⟨W,g,cap⟩ := seed_chain d h (l+1) ((lastMark_lt h (l+1)).trans prev)
  obtain ⟨x,O,tie,f,b,lim⟩ := allocate d prev cap
  obtain ⟨U,Z,pair,twice⟩ := Pair.create g tie f b (d.1.table.ne_of_lt lim)
  rw [← twice h le_rfl] at lim
  obtain ⟨y,A,_,a,edge,top⟩ := allocate d enough (d.1.table.le_of_lt lim)
  have bound := d.1.table.lt_of_le_of_lt (d.1.table.extensive _ _) top
  obtain ⟨u,w,eq⟩ := single d.1 y
  rw [← eq] at bound
  obtain ⟨S',U',W',p,r,_,z⟩ := pair.image w (d.1.table.ne_of_lt bound)
  rw [← z h le_rfl] at bound
  exact ⟨S',_,U',W',edge.same_image a (Shift.of_image w eq r),p,bound⟩

instance pair_at_arith (t : Valid false g e s) (h l : V) : ℒₒᵣ-relation₄ (Pair t h l) :=
  Definable.substitution (l := 4)
    (f := ![fun _ => h, fun _ => l, (· 0), (· 1), (· 2), (· 3)]) (pair_arith t)
    (by simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.forall_fin_zero, and_true]; exact ⟨.const _, .const _, .projection _, .projection _,
        .projection _, .projection _⟩)

def Seed (t : Valid false g e s) (B h l n : V) : Prop :=
  ∃ D S x U W, Chain t h n B D ∧ Edge t h D S ∧ Pair t h l S x U W ∧
    t.table.lt (point t W h) (point t B (lastMark h (l+1+1+1+n)))

theorem seed_arith (t : Valid false g e s) (B h l : V) : ℒₒᵣ-predicate (Seed t B h l) := by
  have d : ℒₒᵣ-predicate[V] (fun n => ∃ D S x U W, Chain t h n B D ∧ Edge t h D S ∧
      Pair t h l S x U W ∧ ¬cmp false g e (coord t B (lastMark h (l+1+1+1+n))) (coord t W h)) := by
    apply Definable.exs
    apply Definable.exs
    apply Definable.exs
    apply Definable.exs
    apply Definable.exs
    apply Definable.and
    · apply DefinableRel₄.comp (P := Chain t) <;> infer_instance
    apply Definable.and
    · apply DefinableRel₃.comp (P := Edge t) <;> infer_instance
    apply Definable.and
    · apply DefinableRel₄.comp (P := Pair t h l) <;> infer_instance
    apply Definable.not
    apply DefinableRel₄.comp (P := cmp false)
    · infer_instance
    · infer_instance
    · apply DefinableFunction₂.comp (F := coord t)
      · infer_instance
      apply DefinableFunction₁.comp (F := lastMark h)
      apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
  exact d.of_iff fun _ => by simp only [Seed, Table.lt, coord, t.rep.le]

theorem prepended (d : Data false g e s B k) (h l : V) :
    ∀ n, lastMark h (l+1+1+1+n) < k → Seed d.1 B h l n := by
  refine Descent.induction ?_ ?_ ?_
  · apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·))
      · apply DefinableFunction₁.comp (F := lastMark h)
        apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
      · infer_instance
    exact seed_arith d.1 B h l
  · intro enough
    rw [add_zero] at enough
    obtain ⟨S,x,U,W,b,pair,top⟩ := seed_pair d enough
    exact ⟨B,S,x,U,W,.nil b.source,b,pair,by rwa [add_zero]⟩
  intro n ih enough
  rw [← add_assoc] at enough
  obtain ⟨D,S,x,U,W,g,b,pair,top⟩ := ih ((lastMark_lt _ _).trans enough)
  let r : Labels s := ⟨x,pair.1⟩
  obtain ⟨y,A,_,f,edge,lim⟩ := allocate d enough (d.1.table.le_of_lt top)
  have bound := d.1.table.lt_of_le_of_lt (d.1.table.extensive _ _) lim
  obtain ⟨u,w,eq⟩ := single d.1 y
  rw [← eq] at bound
  obtain ⟨S',U',W',p,z,_,last⟩ := Pair.image (p := r) pair w (d.1.table.ne_of_lt bound)
  have visible : act d.1 w (point d.1 S h) ≠ d.1.table.e := by
    obtain ⟨_,_,_,_,_,_,first,_⟩ := p
    rw [← z h le_rfl]
    exact first.source.visible
  have mid := d.1.table.ne_of_lt ((act_end d.1 w).strict (b.sep le_rfl le_rfl) visible)
  obtain ⟨B',D',tail,start,endD⟩ := g.image w mid
  have first := edge.same_image f (Shift.of_image w eq start)
  rw [← last h le_rfl] at bound
  exact ⟨D',S',_,U',W',.cons first tail,b.image w endD z visible,p,by rwa [← add_assoc]⟩

theorem paired_supported (d : Data false g e s B k)
    (enough : h+1+(l+3+n)*(2*h+4) ≤ k) :
    ∃ S x U W, Available d.1 h h B S ∧ Pair d.1 h l S x U W ∧
      Present d.1 h B (coord d.1 U 0) n := by
  have size : lastMark h (l+1+1+1+n) < k := by
    have eq : l+1+1+1 = l+3 := by
      rw [add_assoc l 1 1, add_assoc l, show (1:V)+1+1 = 3 by norm_num]
    rw [lt_iff_succ_le, lastMark, eq, add_right_comm h]
    exact enough
  obtain ⟨D,S,x,U,W,g,b,pair,_⟩ := prepended d h l n size
  have base := g.before b
  refine ⟨S,x,U,W,⟨le_rfl,base.gap,base⟩,pair,?_⟩
  obtain ⟨_,_,O,_,_,_,first,into,_⟩ := pair
  have future := (b.trans first).trans into
  exact (present_iff d.1 h B n (point d.1 U 0)).mpr
    ⟨D,g.truncate tsub_le_self,future.sep tsub_le_self zero_le⟩

/-- The height, future length and numerical support can *all* be nonstandard.
The original array of marks itself serves as the base. -/
theorem seed_in_model (f : V↓[ℒₒᵣ] ⊧ F) (h l n : V) :
    ∃ g e s B : V, ∃ d : Data false g e s B (h+1+(l+3+n)*(2*h+4)),
      ∃ S x U W, Available d.1 h h B S ∧ Pair d.1 h l S x U W ∧
        Present d.1 h B (coord d.1 U 0) n := by
  obtain ⟨_,g,_,e,_,s,_,B,_,d⟩ := (sentence_iff false).mp f (h+1+(l+3+n)*(2*h+4))
  exact ⟨g,e,s,B,d,paired_supported d le_rfl⟩

end Cardinals.Triples.Code.Internal
end
