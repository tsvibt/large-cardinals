module

public import Cardinals.Triples.InternalEdges

/-!
# Internally finite chains and geometric restart

A chain is a single arithmetic array of column codes. All lengths and
heights are elements of the ambient PA model. Adjacency suffices by
definable induction, and an image of a chain requires internal choice
only for arithmetic relations on an initial segment.
-/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal
open IsMapping Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {q : Bool} {g e s H h n l i j k S U W B C m u : V} {t : Valid q g e s}

theorem constant_array (x n : V) : ∃ A : V, ∀ i < n, zget A i = x := by
  have d : 𝚺ᴬ₁-Relation (fun _ y : V => y = x) := by definability
  obtain ⟨A,hA,dom,good⟩ := sigmaOne_skolem d (s := under n) (fun _ _ => ⟨_, rfl⟩)
  exact ⟨A, fun _ hi => good _ _ (hA.zget_mem (by simpa [dom] using hi))⟩

/-- Finite choice for an arbitrary arithmetically definable relation. -/
theorem array_choice {R : V → V → Prop} (d : ℒₒᵣ-relation R)
    (ok : ∀ i < n, ∃ y, R i y) : ∃ A : V, ∀ i < n, R i (zget A i) := by
  suffices ∀ k ≤ n, ∃ A : V, ∀ i < k, R i (zget A i) from this n le_rfl
  refine Descent.induction ?_ ?_ ?_
  · apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    apply Definable.exs
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    apply DefinableRel.comp (P := R)
    · infer_instance
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  · exact fun _ => ⟨0, by simp⟩
  intro k ih hk
  obtain ⟨A,good⟩ := ih (le_of_lt (lt_of_lt_of_le (lt_add_one k) hk))
  obtain ⟨y,hy⟩ := ok k (lt_of_lt_of_le (lt_add_one k) hk)
  obtain ⟨Y,hY⟩ := constant_array y 1
  obtain ⟨D,first,last⟩ := append_letters A k Y 1
  refine ⟨D, ?_⟩
  intro i hi
  rcases (lt_succ_iff_le.mp hi).lt_or_eq with lt | rfl
  · rw [first i lt]
    exact good i lt
  · have eq := (last 0 _root_.zero_lt_one).trans (hY 0 _root_.zero_lt_one)
    rw [add_zero] at eq
    rwa [eq]

/-- A path uses exactly the entries from zero through l, inclusive. -/
def Path (t : Valid q g e s) (h l C : V) : Prop :=
  (∀ i ≤ l, Column t h (zget C i)) ∧
    ∀ i j, i < j → j ≤ l → Edge t h (zget C i) (zget C j)

def Chain (t : Valid q g e s) (h l S U : V) : Prop :=
  ∃ C, Path t h l C ∧ zget C 0 = S ∧ zget C l = U

instance path_arith (t : Valid q g e s) : ℒₒᵣ-relation₃ (Path t) := by
  unfold Path
  apply Definable.and
  · apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    apply DefinableRel.comp (P := Column t)
    · infer_instance
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  apply Definable.all
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
  apply DefinableRel₃.comp (P := Edge t)
  · infer_instance
  · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  · apply DefinableFunction₂.comp (F := zget) <;> infer_instance

instance chain_arith (t : Valid q g e s) : ℒₒᵣ-relation₄ (Chain t) := by
  unfold Chain
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel₃.comp (P := Path t) <;> infer_instance
  apply Definable.and <;> apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  · infer_instance
  · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  · infer_instance

theorem Path.of_adjacent (cols : ∀ i ≤ l, Column t h (zget C i))
    (step : ∀ i < l, Edge t h (zget C i) (zget C (i+1))) : Path t h l C := by
  refine ⟨cols, ?_⟩
  intro i
  refine Descent.induction ?_ ?_ ?_
  · apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    apply DefinableRel₃.comp (P := Edge t)
    · infer_instance
    · infer_instance
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  · simp
  intro j ih ij jl
  have hj := lt_iff_succ_le.mpr jl
  rcases (lt_succ_iff_le.mp ij).lt_or_eq with lt | rfl
  · exact (ih lt hj.le).trans (step j hj)
  · exact step _ hj

theorem Path.end_le (p : Path t h l C) (il : i ≤ l) :
    t.table.le (point t (zget C i) h) (point t (zget C l) h) := by
  rcases il.lt_or_eq with lt | rfl
  · exact t.table.le_of_lt ((p.2 _ _ lt le_rfl).sep le_rfl le_rfl)
  · exact t.table.le_refl _

/-- Simultaneous images of all columns of an internal path. -/
theorem Path.image (p : Path t h l C) (w : ValidWord s u m)
    (live : act t w (point t (zget C l) h) ≠ t.table.e) :
    ∃ D, Path t h l D ∧ ∀ i ≤ l, Image t h w (zget C i) (zget D i) := by
  let R := fun i A => ∀ j < h+1, zget A j = run m g u (zget (zget C i) j)
  have d : ℒₒᵣ-relation[V] R := by
    unfold R
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    apply DefinableFunction₄.comp (F := run)
    · infer_instance
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := zget)
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    · infer_instance
  obtain ⟨D,hD⟩ := array_choice (n := l+1) d (fun i _ => map_letters g u m (zget C i) (h+1))
  have images (i) (hi : i ≤ l) : Image t h w (zget C i) (zget D i) :=
    image_of_values (p.1 i hi) w (hD i (le_iff_lt_succ.mp hi))
  have alive (i) (hi : i ≤ l) := t.table.tie_ne_of_le ((act_end t w).le (p.end_le hi)) live
  exact ⟨D, ⟨fun i hi => (p.1 i hi).image w (images i hi) (alive i hi),
    fun i j ij jl => (p.2 i j ij jl).image w (images i (ij.le.trans jl)) (images j jl)
      (alive j jl)⟩, images⟩

namespace Chain

theorem nil (c : Column t h S) : Chain t h 0 S S := by
  obtain ⟨C,r⟩ := constant_array S 1
  have e := r 0 _root_.zero_lt_one
  refine ⟨C, ⟨?_, ?_⟩, e, e⟩
  · intro i hi
    rw [r i (lt_of_le_of_lt hi _root_.zero_lt_one)]
    exact c
  · intro i j ij j0
    exact False.elim ((not_lt_of_ge zero_le) (lt_of_lt_of_le ij j0))

theorem source (a : Chain t h l S U) : Column t h S := by
  obtain ⟨_,p,rfl,_⟩ := a
  exact p.1 _ zero_le

theorem target (a : Chain t h l S U) : Column t h U := by
  obtain ⟨_,p,_,rfl⟩ := a
  exact p.1 _ le_rfl

theorem end_le (a : Chain t h l S U) : t.table.le (point t S h) (point t U h) := by
  obtain ⟨_,p,rfl,rfl⟩ := a
  exact p.end_le zero_le

theorem next (a : Chain t h l U W) (b : Edge t h S U) : Edge t h S W := by
  obtain ⟨_,p,rfl,rfl⟩ := a
  rcases (show 0 ≤ l from zero_le).eq_or_lt with he | lt
  · rwa [← he]
  · exact b.trans (p.2 _ _ lt le_rfl)

theorem before (a : Chain t h l S U) (b : Edge t h U W) : Edge t h S W := by
  obtain ⟨_,p,rfl,rfl⟩ := a
  rcases (show 0 ≤ l from zero_le).eq_or_lt with he | lt
  · rwa [he]
  · exact (p.2 _ _ lt le_rfl).trans b

theorem truncate (a : Chain t h l S U) (kh : k ≤ h) : Chain t k l S U := by
  obtain ⟨C,p,rfl,rfl⟩ := a
  exact ⟨C, ⟨fun i hi => (p.1 i hi).truncate kh,
    fun i j ij jl => (p.2 i j ij jl).truncate kh⟩, rfl, rfl⟩

theorem image (a : Chain t h l S U) (w : ValidWord s u m)
    (live : act t w (point t U h) ≠ t.table.e) :
    ∃ S' U', Chain t h l S' U' ∧ Image t h w S S' ∧ Image t h w U U' := by
  obtain ⟨_,p,rfl,rfl⟩ := a
  obtain ⟨D,d,images⟩ := p.image w live
  exact ⟨_,_,⟨D,d,rfl,rfl⟩,images _ zero_le,images _ le_rfl⟩

/-- Split the array to obtain a prefix and a reindexed suffix. -/
theorem split_add (a : Chain t h (k+n) S U) :
    ∃ D, Chain t h k S D ∧ Chain t h n D U := by
  obtain ⟨C,p,rfl,rfl⟩ := a
  have d : ℒₒᵣ-relation[V] (fun i y => y = zget C (k+i)) := by
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₂.comp (F := zget)
    · infer_instance
    apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  obtain ⟨D,hD⟩ := array_choice (n := n+1) d (fun _ _ => ⟨_,rfl⟩)
  have shift (i) (hi : i ≤ n) : zget D i = zget C (k+i) := hD i (le_iff_lt_succ.mp hi)
  refine ⟨zget C k, ⟨C,⟨?_,?_⟩,rfl,rfl⟩,D,⟨?_,?_⟩,by simpa using shift 0 zero_le,shift n le_rfl⟩
  · exact fun i hi => p.1 i (hi.trans le_self_add)
  · exact fun i j ij jk => p.2 i j ij (jk.trans le_self_add)
  · intro i hi
    rw [shift _ hi]
    exact p.1 _ (add_le_add_right hi k)
  · intro i j ij jn
    rw [shift i (ij.le.trans jn), shift j jn]
    exact p.2 _ _ (add_lt_add_right ij k) (add_le_add_right jn k)

theorem split_at (a : Chain t h l S U) (kl : k ≤ l) :
    ∃ D, Chain t h k S D ∧ Chain t h (l-k) D U :=
  split_add (by rwa [add_tsub_cancel_of_le kl])

theorem split (a : Chain t h (l+1) S U) :
    ∃ D, Edge t h S D ∧ Chain t h l D U := by
  rw [add_comm] at a
  obtain ⟨D,⟨C,p,rfl,rfl⟩,tail⟩ := a.split_add
  exact ⟨_,p.2 0 1 _root_.zero_lt_one le_rfl,tail⟩

theorem cons (b : Edge t h S U) (a : Chain t h l U W) : Chain t h (l+1) S W := by
  obtain ⟨C,p,rfl,rfl⟩ := a
  obtain ⟨A,f⟩ := constant_array S 1
  obtain ⟨D,hd,tl⟩ := append_letters A 1 C (l+1)
  have head := (hd 0 _root_.zero_lt_one).trans (f 0 _root_.zero_lt_one)
  have shift (i) (hi : i ≤ l) : zget D (i+1) = zget C i := by
    rw [add_comm]
    exact tl i (le_iff_lt_succ.mp hi)
  have pred (i : V) (hi : 0 < i) : ∃ j, i = j+1 := by
    obtain ⟨j,hj⟩ := le_iff_exists_add.mp (lt_iff_succ_le.mp hi)
    exact ⟨j,by simpa [add_comm] using hj⟩
  refine ⟨D, Path.of_adjacent ?_ ?_, head, shift l le_rfl⟩
  · intro i hi
    rcases (show 0 ≤ i from zero_le).eq_or_lt with rfl | pos
    · rw [head]
      exact b.source
    obtain ⟨j,rfl⟩ := pred i pos
    have jl := le_of_add_le_add_right hi
    rw [shift j jl]
    exact p.1 _ jl
  · intro i hi
    have il := lt_succ_iff_le.mp hi
    rw [shift i il]
    rcases (show 0 ≤ i from zero_le).eq_or_lt with rfl | pos
    · rw [head]
      exact b
    obtain ⟨j,rfl⟩ := pred i pos
    rw [shift j ((lt_add_one j).le.trans il)]
    exact p.2 _ _ (lt_add_one j) il

theorem change_source (a : Chain t h l S W) (c : Column t h U)
    (ties : ∀ i ≤ h, t.table.tie (point t S i) (point t U i)) :
    ∃ R, Chain t h l U R ∧ t.table.tie (point t W h) (point t R h) := by
  rcases (show 0 ≤ l from zero_le).eq_or_lt with rfl | pos
  · obtain ⟨_,_,rfl,rfl⟩ := a
    exact ⟨U,.nil c,ties h le_rfl⟩
  obtain ⟨j,hj⟩ := le_iff_exists_add.mp (lt_iff_succ_le.mp pos)
  have eq : l = j+1 := by simpa [add_comm] using hj
  rw [eq] at a ⊢
  obtain ⟨D,b,tail⟩ := a.split
  exact ⟨W,.cons (b.change_source c ties) tail,t.table.tie_refl _⟩

end Chain

/-- A height truncation keeps the strict separation from the *original*
last base coordinate. -/
structure Available (t : Valid q g e s) (H h B U : V) : Prop where
  height : h ≤ H
  start : t.table.lt (point t B H) (point t U 0)
  edge : Edge t h B U

/-- Support is always measured one level below the original trial height. -/
def Present (t : Valid q g e s) (H B y n : V) : Prop :=
  ∃ D, Chain t (H-1) n B D ∧ ¬cmp q g e y (coord t D (H-1))

theorem present_iff (t : Valid q g e s) (H B n : V) (y : Labels s) :
    Present t H B y n ↔
      ∃ D, Chain t (H-1) n B D ∧ t.table.lt (point t D (H-1)) y := by
  unfold Present Table.lt coord
  simp only [t.rep.le]

instance available_arith (t : Valid q g e s) : ℒₒᵣ-relation₄ (Available t) := by
  have d : ℒₒᵣ-relation₄[V] (fun H h B U => h ≤ H ∧
      ¬cmp q g e (coord t U 0) (coord t B H) ∧ Edge t h B U) := by
    apply Definable.and
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    apply Definable.and
    · apply Definable.not
      apply DefinableRel₄.comp (P := cmp q)
      · infer_instance
      · infer_instance
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    apply DefinableRel₃.comp (P := Edge t) <;> infer_instance
  refine d.of_iff ?_
  intro v
  constructor
  · intro a
    exact ⟨a.height, fun k => a.start ((t.rep.le _ _).mp k), a.edge⟩
  · rintro ⟨h,st,edge⟩
    exact ⟨h,fun k => st ((t.rep.le _ _).mpr k),edge⟩

instance present_arith (t : Valid q g e s) (H : V) : ℒₒᵣ-relation₃ (Present t H) := by
  unfold Present
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel₄.comp (P := Chain t) <;> infer_instance
  apply Definable.not
  apply DefinableRel₄.comp (P := cmp q)
  · infer_instance
  · infer_instance
  · infer_instance
  · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance

theorem Present.mono {y y' : Labels s} (p : Present t H B y n) (hy : t.table.le y y') :
    Present t H B y' n := by
  obtain ⟨D,d,b⟩ := (present_iff t H B n y).mp p
  exact (present_iff t H B n y').mpr ⟨D,d,t.table.lt_of_lt_of_le b hy⟩

theorem Present.down {y : Labels s} (p : Present t H B y n) (kn : k ≤ n) :
    Present t H B y k := by
  obtain ⟨D,d,b⟩ := (present_iff t H B n y).mp p
  obtain ⟨X,head,tail⟩ := d.split_at kn
  exact (present_iff t H B k y).mpr ⟨X,head,t.table.lt_of_le_of_lt tail.end_le b⟩

namespace Available

theorem truncate (a : Available t H h B U) (kh : k ≤ h) : Available t H k B U :=
  ⟨kh.trans a.height,a.start,a.edge.truncate kh⟩

theorem next (a : Available t H h B U) (b : Edge t h U W) : Available t H h B W :=
  ⟨a.height,t.table.lt_trans a.start (b.sep zero_le zero_le),a.edge.trans b⟩

theorem follow (a : Available t H h B U) (d : Chain t h n U W) : Available t H h B W := by
  obtain ⟨C,p,rfl,rfl⟩ := d
  rcases (show 0 ≤ n from zero_le).eq_or_lt with rfl | pos
  · exact a
  · exact a.next (p.2 0 n pos le_rfl)

theorem image (a : Available t H h B U) (base : Column t H B) (w : ValidWord s u m)
    (fixed : ∀ x, t.table.le x (point t B H) → t.table.tie (act t w x) x)
    {W : V} (d : Image t h w U W) (live : act t w (point t U h) ≠ t.table.e) :
    Available t H h B W := by
  obtain ⟨D,b⟩ := a.edge.source.exists_image w
  refine ⟨a.height,?_,(a.edge.image w b d live).change_source a.edge.source ?_⟩
  · rw [d 0 zero_le]
    exact t.table.lt_of_lt_of_le a.start (extensive t w _)
  · intro i ih
    rw [b i ih]
    exact fixed _ (base.mono (ih.trans a.height) le_rfl)

/-- One height buys a new chain of arbitrary supported internal length.
The support chain is truncated before the transporting word is applied. -/
theorem restart (a : Available t H (h+1) B U)
    (p : Present t H B (coord t U 0) n) :
    ∃ R, Chain t h n U R ∧ t.table.lt (point t R h) (point t U (h+1)) ∧
      Available t H h B R := by
  obtain ⟨D,d,b⟩ := (present_iff t H B n (point t U 0)).mp p
  have hh : h ≤ H-1 := le_tsub_of_add_le_right a.height
  have short := d.truncate hh
  have below := t.table.lt_of_le_of_lt (d.target.mono hh le_rfl) b
  obtain ⟨m,u,w,_,eq,cap⟩ := a.edge.at_pos (lt_add_one h) le_rfl
  have mono := a.edge.target.mono zero_le (lt_add_one h).le
  have lim := t.table.le_trans ((act_end t w).le mono) cap
  have high := t.table.tie_ne_of_le lim a.edge.target.visible
  have last := t.table.lt_of_lt_of_le ((act_end t w).strict below high) lim
  obtain ⟨A,Z,chain,f,r⟩ := short.image w (t.table.ne_of_lt last)
  have start := a.truncate (lt_add_one h).le
  obtain ⟨R,g',tie⟩ := chain.change_source start.edge.target
    (fun i ih => by rw [f i ih]; exact eq i ih)
  rw [r h le_rfl] at tie
  exact ⟨R,g',t.table.lt_of_le_of_lt tie.2 last,start.follow g'⟩

theorem successor (a : Available t (h+1) (h+1) B U)
    (p : Present t (h+1) B (coord t U 0) n) :
    Present t (h+1) B (coord t U (h+1)) (n+1) := by
  obtain ⟨R,d,b,_⟩ := a.restart p
  apply (present_iff t (h+1) B (n+1) (point t U (h+1))).mpr
  rw [add_tsub_cancel_right]
  exact ⟨R,.cons (a.edge.truncate (lt_add_one h).le) d,b⟩

end Available

/-- A pointwise left translation on the occupied portion of a column. -/
def Shift (t : Valid q g e s) (h p S U : V) : Prop :=
  ∀ i ≤ h, coord t U i = op g p (coord t S i)

instance op_arith : ℒₒᵣ-function₃[V] op :=
  FFL.FirstOrder.Defined.to_definable ⟨op_defined.df⟩

instance shift_arith (t : Valid q g e s) : ℒₒᵣ-relation₄ (Shift t) := by
  unfold Shift
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
  apply DefinableFunction₃.comp (F := op)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance

variable {p : Labels s} {O P S' U' : V}

theorem Shift.read (b : Shift t h p S U) (hi : i ≤ h) :
    point t U i = t.table.op p (point t S i) := Subtype.ext (b i hi)

theorem Shift.truncate {x : V} (b : Shift t h x S U) (kh : k ≤ h) : Shift t k x S U :=
  fun i hi => b i (hi.trans kh)

theorem Shift.as_image (b : Shift t h p S U) (w : ValidWord s u m)
    (eq : act t w = t.table.op p) : Image t h w S U := by
  intro i hi
  rw [eq]
  exact b.read hi

theorem Shift.of_image (w : ValidWord s u m) (eq : act t w = t.table.op p)
    (b : Image t h w S U) : Shift t h p S U := by
  intro i hi
  have h := b i hi
  rw [eq] at h
  exact congrArg Subtype.val h

theorem Shift.image (b : Shift t h p S U) (w : ValidWord s u m)
    (f : Image t h w S S') (d : Image t h w U U') :
    Shift t h (act t w p) S' U' := by
  intro i hi
  have eq := d i hi
  rw [b.read hi, (act_end t w).map_op, ← f i hi] at eq
  exact congrArg Subtype.val eq

/-- Two past columns are represented by the codes O and P. They are
left translates once and twice, with both edges entering the present. -/
def Pair (t : Valid q g e s) (h l S p U W : V) : Prop :=
  p ∈ s ∧ ties q g e p (coord t S 0) ∧
    ∃ O P, Shift t h p S O ∧ Shift t h p O P ∧ Edge t h S O ∧
      Edge t h O U ∧ Edge t h P U ∧ Chain t h l U W

instance pair_arith (t : Valid q g e s) : Language.DefinableRel₆ ℒₒᵣ (Pair t) := by
  unfold Pair
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₄.comp (P := ties q)
    · infer_instance
    · infer_instance
    · infer_instance
    · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
  apply Definable.exs
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel₄.comp (P := Shift t) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₄.comp (P := Shift t) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := Edge t) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := Edge t) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := Edge t) <;> infer_instance
  apply DefinableRel₄.comp (P := Chain t) <;> infer_instance

namespace Pair

theorem fix (a : Pair t h l S p U W) : t.table.Fix (t.table.op p) (point t S 0) :=
  t.table.left_fix ((t.rep.tied p (point t S 0)).mp a.2.1).2

theorem past (a : Pair t h l S p U W) :
    ∃ O P, Shift t h p S O ∧ Shift t h p O P ∧ Edge t h O P := by
  obtain ⟨_,_,O,P,b,d,a,_,c,_⟩ := a
  obtain ⟨u,w,eq⟩ := single t p
  have db := d.as_image w eq
  refine ⟨O,P,b,d,a.image w (b.as_image w eq) db ?_⟩
  rw [← db h le_rfl]
  exact c.source.visible

/-- Pair creation requires only the second iterate of the new row to
survive on the final coordinate of the old chain. -/
theorem create (d : Chain t h (l+1) S W) (head : t.table.tie p (point t S 0))
    (b : Shift t h p S O) (a : Edge t h S O)
    (live : t.table.op p (t.table.op p (point t W h)) ≠ t.table.e) :
    ∃ U Z, Pair t h l S p U Z ∧
      ∀ i ≤ h, point t Z i = t.table.op p (t.table.op p (point t W i)) := by
  obtain ⟨D,e,tail⟩ := d.split
  obtain ⟨u,w,eq⟩ := single t p
  have f := b.as_image w eq
  rw [← eq] at live
  obtain ⟨D',W',one,r,z⟩ := tail.image w (t.table.tie_ne_of_le (extensive t w _) live)
  rw [← z h le_rfl] at live
  obtain ⟨U,Z,two,r',z'⟩ := one.image w live
  obtain ⟨P,op⟩ := a.target.exists_image w
  have im := e.image w f r (by rw [← r h le_rfl]; exact one.source.visible)
  have first : act t w (point t D' h) ≠ t.table.e := by
    rw [← r' h le_rfl]
    exact two.source.visible
  refine ⟨U,Z, ⟨p.property,(t.rep.tied _ _).mpr head,O,P,b,Shift.of_image w eq op,
    a,(a.trans im).image w f r' first,im.image w op r' first,two⟩,?_⟩
  intro i hi
  rw [z' i hi, z i hi, eq]

theorem image (a : Pair t h l S p U W) (w : ValidWord s u m)
    (live : act t w (point t W h) ≠ t.table.e) :
    ∃ S' U' W', Pair t h l S' (act t w p) U' W' ∧
      Image t h w S S' ∧ Image t h w U U' ∧ Image t h w W W' := by
  obtain ⟨_,tie,O,P,f,d,b,c,k,chain⟩ := a
  obtain ⟨U',W',tail,start,last⟩ := chain.image w live
  obtain ⟨S',s⟩ := b.source.exists_image w
  obtain ⟨O',o⟩ := b.target.exists_image w
  obtain ⟨P',r⟩ := k.source.exists_image w
  have vis : act t w (point t U h) ≠ t.table.e := by
    rw [← start h le_rfl]
    exact tail.source.visible
  have mid := c.image w o start vis
  have top : act t w (point t O h) ≠ t.table.e := by
    rw [← o h le_rfl]
    exact mid.source.visible
  refine ⟨S',U',W',⟨(act t w p).property,?_,O',P',f.image w s o,d.image w o r,
    b.image w s o top,mid,k.image w r start vis,tail⟩,s,start,last⟩
  apply (t.rep.tied (act t w p) (point t S' 0)).mpr
  rw [s 0 zero_le]
  exact (act_end t w).tie ((t.rep.tied p (point t S 0)).mp tie)

variable {x : V}

theorem truncate (a : Pair t h l S x U W) (kh : k ≤ h) : Pair t k l S x U W := by
  obtain ⟨p,tie,O,P,f,d,b,c,r,chain⟩ := a
  exact ⟨p,tie,O,P,f.truncate kh,d.truncate kh,b.truncate kh,c.truncate kh,r.truncate kh,
    chain.truncate kh⟩

theorem advance (a : Pair t h l S x U W) (kl : k ≤ l) :
    ∃ D, Chain t h k U D ∧ Pair t h (l-k) S x D W := by
  obtain ⟨p,tie,O,P,f,d,b,c,r,chain⟩ := a
  obtain ⟨D,head,tail⟩ := chain.split_at kl
  exact ⟨D,head,p,tie,O,P,f,d,b,head.next c,head.next r,tail⟩

theorem restart (pair : Pair t (h+1) l S x U W) (a : Available t H (h+1) B S)
    (p : Present t H B (coord t U 0) n) :
    ∃ R, Pair t h n S x U R ∧ t.table.lt (point t R h) (point t U (h+1)) ∧
      Available t H h B S := by
  obtain ⟨ok,tie,O,P,f,d,b,c,r,_⟩ := pair
  obtain ⟨R,chain,lt,_⟩ := ((a.next b).next c).restart p
  have le := (lt_add_one h).le
  exact ⟨R,⟨ok,tie,O,P,f.truncate le,d.truncate le,b.truncate le,c.truncate le,
    r.truncate le,chain⟩,lt,a.truncate le⟩

/-- The second restart may depend on the position reached in the first
new chain, without any bound on its length from the earlier allocation. -/
theorem two_restarts (pair : Pair t (h+1+1) l S x U W) (a : Available t H (h+1+1) B S)
    (p : Present t H B (coord t U 0) n) :
    ∃ R, Pair t (h+1) n S x U R ∧ t.table.lt (point t R (h+1)) (point t U (h+1+1)) ∧
      ∀ k ≤ n, ∃ D, Chain t (h+1) k U D ∧ Pair t (h+1) (n-k) S x D R ∧
        ∀ m, Present t H B (coord t D 0) m →
          ∃ Z, Pair t h m S x D Z ∧ t.table.lt (point t Z h) (point t D (h+1)) ∧
            Available t H h B S := by
  obtain ⟨R,first,bound,start⟩ := pair.restart a p
  refine ⟨R,first,bound,?_⟩
  intro k kn
  obtain ⟨D,head,tail⟩ := first.advance kn
  exact ⟨D,head,tail,fun _ present => tail.restart start present⟩

end Pair

end Cardinals.Triples.Code.Internal
end
