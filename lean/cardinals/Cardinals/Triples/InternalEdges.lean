module

public import Cardinals.Triples.InternalWords

/-!
# Internally indexed columns and edges

A column is an array of label numbers read through a height in the PA
model. An edge quantifies over *coded* words, including words of nonstandard
length. Neither the height nor the positions need to be standard.
-/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal
open IsMapping Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {q : Bool} {g e s h i j k S U W S' U' m u : V} {t : Valid q g e s}

instance get_arith : ℒₒᵣ-function₂[V] zget :=
  FFL.FirstOrder.Defined.to_definable ⟨zget_defined.df⟩

instance mem_arith : ℒₒᵣ-relation[V] (· ∈ ·) :=
  FFL.FirstOrder.Defined.to_definable ⟨bit_defined.df⟩

instance cmp_arith (q : Bool) : ℒₒᵣ-relation₄[V] (cmp q) :=
  FFL.FirstOrder.Defined.to_definable ⟨(cmp_defined q).df⟩

instance ties_arith (q : Bool) : ℒₒᵣ-relation₄[V] (ties q) :=
  FFL.FirstOrder.Defined.to_definable ⟨(ties_defined q).df⟩

instance le_arith : ℒₒᵣ-relation[V] (· ≤ ·) := by
  have d : ℒₒᵣ-relation[V] (fun i j => ¬ j < i) := by definability
  exact d.of_iff fun _ => not_lt.symm

/-- Read a label, defaulting to the unit outside the carrier. Visibility and
strict increase exclude this default on every used coordinate. -/
def point (t : Valid q g e s) (S i : V) : Labels s := open Classical in
  if h : zget S i ∈ s then ⟨zget S i, h⟩ else t.table.e

def coord (t : Valid q g e s) (S i : V) := (point t S i).val

theorem point_val (t : Valid q g e s) (hi : zget S i ∈ s) :
    (point t S i).val = zget S i := by simp [point, hi]

instance coord_arith (t : Valid q g e s) : ℒₒᵣ-function₂ (coord t) := by
  have d : ℒₒᵣ-relation₃[V] (fun z A i =>
      (zget A i ∈ s ∧ z = zget A i) ∨ (¬zget A i ∈ s ∧ z = e)) := by
    apply Definable.or
    · apply Definable.and
      · apply DefinableRel.comp (P := (· ∈ ·))
        · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
        · infer_instance
      · apply DefinableRel.comp (P := Eq)
        · infer_instance
        · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    · apply Definable.and
      · apply Definable.not
        apply DefinableRel.comp (P := (· ∈ ·))
        · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
        · infer_instance
      · apply DefinableRel.comp (P := Eq) <;> infer_instance
  refine d.of_iff ?_
  intro v
  change v 0 = coord t (v 1) (v 2) ↔ _
  by_cases hv : zget (v 1) (v 2) ∈ s <;> simp [coord, point, hv, Valid.table]

structure Column (t : Valid q g e s) (h S : V) : Prop where
  strict : ∀ ⦃i j⦄, i < j → j ≤ h → t.table.lt (point t S i) (point t S j)
  visible : point t S h ≠ t.table.e

instance column_arith (t : Valid q g e s) : ℒₒᵣ-relation (Column t) := by
  have d : ℒₒᵣ-relation[V] (fun h S =>
      (∀ i j : V, i < j → j ≤ h → ¬cmp q g e (coord t S j) (coord t S i)) ∧
        ¬coord t S h = e) := by
    apply Definable.and
    · apply Definable.all
      apply Definable.all
      apply Definable.imp
      · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
      apply Definable.imp
      · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
      apply Definable.not
      apply DefinableRel₄.comp (P := cmp q)
      · infer_instance
      · infer_instance
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    · apply Definable.not
      apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      · infer_instance
  refine d.of_iff ?_
  intro v
  constructor
  · intro c
    exact ⟨fun _ _ ij jh r => c.strict ij jh ((t.rep.le _ _).mp r),
      fun he => c.visible (Subtype.ext he)⟩
  · rintro ⟨r, ne⟩
    exact ⟨fun i j ij jh k => r i j ij jh ((t.rep.le _ _).mpr k),
      fun he => ne (congrArg Subtype.val he)⟩

namespace Column

theorem mono (c : Column t h S) (ij : i ≤ j) (jh : j ≤ h) :
    t.table.le (point t S i) (point t S j) := by
  rcases ij.lt_or_eq with lt | rfl
  · exact t.table.le_of_lt (c.strict lt jh)
  · exact t.table.le_refl _

theorem truncate (c : Column t h S) (kh : k ≤ h) : Column t k S :=
  ⟨fun _ _ ij jk => c.strict ij (jk.trans kh),
   t.table.tie_ne_of_le (c.mono kh le_rfl) c.visible⟩

theorem mem (c : Column t h S) (ih : i ≤ h) : zget S i ∈ s := by
  by_contra bad
  exact (c.truncate ih).visible (by simp [point,bad])

theorem val (c : Column t h S) (ih : i ≤ h) : (point t S i).val = zget S i :=
  point_val t (c.mem ih)

end Column

/-- The image column is specified only on the occupied interval. -/
def Image (t : Valid q g e s) (h : V) (w : ValidWord s u m) (S S' : V) : Prop :=
  ∀ i ≤ h, point t S' i = act t w (point t S i)

theorem image_of_values (c : Column t h S) (w : ValidWord s u m)
    (f : ∀ i < h+1, zget S' i = run m g u (zget S i)) : Image t h w S S' := by
  intro i ih
  have eq := f i (le_iff_lt_succ.mp ih)
  have ok : zget S' i ∈ s := eq.symm ▸ closed t w (c.mem ih)
  apply Subtype.ext
  change (point t S' i).val = run m g u (point t S i)
  rw [point_val t ok, c.val ih, eq]

theorem Column.exists_image (c : Column t h S) (w : ValidWord s u m) :
    ∃ S', Image t h w S S' := by
  obtain ⟨S', f⟩ := map_letters g u m S (h+1)
  exact ⟨S', image_of_values c w f⟩

theorem Column.image (c : Column t h S) (w : ValidWord s u m)
    (f : Image t h w S S') (live : act t w (point t S h) ≠ t.table.e) :
    Column t h S' where
  strict i j ij jh := by
    rw [f i (ij.le.trans jh), f j jh]
    exact (act_end t w).strict (c.strict ij jh)
      (t.table.tie_ne_of_le ((act_end t w).le (c.mono jh le_rfl)) live)
  visible := by rw [f h le_rfl]; exact live

/-- The witness for positions i < j within an edge. -/
def Position (t : Valid q g e s) (S U i j : V) : Prop :=
  ∃ n v, ∃ p : ValidWord s v n, t.table.Fix (act t p) (point t S 0) ∧
    (∀ k ≤ i, t.table.tie (act t p (point t S k)) (point t U k)) ∧
      t.table.le (act t p (point t U i)) (point t U j)

structure Edge (t : Valid q g e s) (h S U : V) : Prop where
  source : Column t h S
  target : Column t h U
  gap : t.table.lt (point t S h) (point t U 0)
  at_pos : ∀ ⦃i j⦄, i < j → j ≤ h → Position t S U i j

namespace Edge

theorem sep (a : Edge t h S U) (ih : i ≤ h) (jh : j ≤ h) :
    t.table.lt (point t S i) (point t U j) :=
  t.table.lt_of_le_of_lt (a.source.mono ih le_rfl)
    (t.table.lt_of_lt_of_le a.gap (a.target.mono zero_le jh))

theorem truncate (a : Edge t h S U) (kh : k ≤ h) : Edge t k S U where
  source := a.source.truncate kh
  target := a.target.truncate kh
  gap := a.sep kh zero_le
  at_pos _ _ ij jk := a.at_pos ij (jk.trans kh)

theorem image (a : Edge t h S U) (w : ValidWord s u m)
    (f : Image t h w S S') (d : Image t h w U U')
    (live : act t w (point t U h) ≠ t.table.e) : Edge t h S' U' where
  source := a.source.image w f (t.table.ne_of_lt ((act_end t w).strict (a.sep le_rfl le_rfl) live))
  target := a.target.image w d live
  gap := by
    rw [f h le_rfl, d 0 zero_le]
    exact (act_end t w).strict a.gap
      (t.table.tie_ne_of_le ((act_end t w).le (a.target.mono zero_le le_rfl)) live)
  at_pos i j ij jh := by
    obtain ⟨n,v,p,fixed,eqs,cap⟩ := a.at_pos ij jh
    obtain ⟨z,r,fr,comm⟩ := transport t w p fixed
    refine ⟨n,z,r,?_,?_,?_⟩
    · rw [f 0 zero_le]
      exact fr
    · intro k ki
      have kh := ki.trans (ij.le.trans jh)
      rw [f k kh, d k kh, comm]
      exact (act_end t w).tie (eqs k ki)
    · rw [d i (ij.le.trans jh), d j jh, comm]
      exact (act_end t w).le cap

theorem trans (a : Edge t h S U) (b : Edge t h U W) : Edge t h S W where
  source := a.source
  target := b.target
  gap := t.table.lt_trans a.gap (b.sep zero_le zero_le)
  at_pos i j ij jh := by
    obtain ⟨n,v,p,fp,pu,cap⟩ := a.at_pos ij jh
    obtain ⟨m,u,w,fw,uw,last⟩ := b.at_pos ij jh
    obtain ⟨z,r,fr,comm⟩ := transport t w p fp
    refine ⟨n,z,r,fr.mono (extensive t w _),?_,?_⟩
    · intro k ki
      have fk := fw _ (a.sep (ki.trans (ij.le.trans jh)) zero_le)
      apply t.table.tie_trans ((act_end t r).tie (t.table.tie_symm fk))
      rw [comm]
      exact t.table.tie_trans ((act_end t w).tie (pu k ki)) (uw k ki)
    · apply t.table.le_trans ((act_end t r).le (uw i le_rfl).2)
      rw [comm]
      have mid := t.table.le_of_lt (b.sep jh (ij.le.trans jh))
      exact t.table.le_trans ((act_end t w).le (t.table.le_trans cap mid)) last

theorem change_source (a : Edge t h S U) (c : Column t h S')
    (ties : ∀ i ≤ h, t.table.tie (point t S i) (point t S' i)) : Edge t h S' U where
  source := c
  target := a.target
  gap := t.table.lt_of_le_of_lt (ties h le_rfl).2 a.gap
  at_pos i j ij jh := by
    obtain ⟨n,v,p,fp,eq,cap⟩ := a.at_pos ij jh
    refine ⟨n,v,p,fp.mono (ties 0 zero_le).2,?_,cap⟩
    intro k ki
    have kh := ki.trans (ij.le.trans jh)
    exact t.table.tie_trans ((act_end t p).tie (t.table.tie_symm (ties k kh))) (eq k ki)

end Edge

instance validWord_arith : ℒₒᵣ-relation₃[V] ValidWord := by
  unfold ValidWord
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  · apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    · infer_instance

instance position_arith (t : Valid q g e s) : ℒₒᵣ-relation₄ (Position t) := by
  have d : ℒₒᵣ-relation₄[V] (fun S U i j => ∃ n v, ValidWord s v n ∧
      (∀ k < n, cmp q g e (coord t S 0) (zget v k)) ∧
      (∀ k ≤ i, ties q g e (run n g v (coord t S k)) (coord t U k)) ∧
      cmp q g e (run n g v (coord t U i)) (coord t U j)) := by
    apply Definable.exs
    apply Definable.exs
    apply Definable.and
    · apply DefinableRel₃.comp (P := ValidWord) <;> infer_instance
    apply Definable.and
    · apply Definable.all
      apply Definable.imp
      · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
      apply DefinableRel₄.comp (P := cmp q)
      · infer_instance
      · infer_instance
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    apply Definable.and
    · apply Definable.all
      apply Definable.imp
      · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
      apply DefinableRel₄.comp (P := ties q)
      · infer_instance
      · infer_instance
      · apply DefinableFunction₄.comp (F := run)
        · infer_instance
        · infer_instance
        · infer_instance
        · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    apply DefinableRel₄.comp (P := cmp q)
    · infer_instance
    · infer_instance
    · apply DefinableFunction₄.comp (F := run)
      · infer_instance
      · infer_instance
      · infer_instance
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
  refine d.of_iff ?_
  intro a
  constructor
  · rintro ⟨n,v,p,fix,eq,cap⟩
    refine ⟨n,v,p,(act_fix_iff t p (point t (a 0) 0)).mp fix,?_,?_⟩
    · exact fun k hk => (t.rep.tied (act t p (point t (a 0) k)) (point t (a 1) k)).mpr (eq k hk)
    · exact (t.rep.le (act t p (point t (a 1) (a 2))) (point t (a 1) (a 3))).mpr cap
  · rintro ⟨n,v,p,high,eq,cap⟩
    refine ⟨n,v,p,act_fix t p high,?_,?_⟩
    · exact fun k hk => (t.rep.tied (act t p (point t (a 0) k)) (point t (a 1) k)).mp (eq k hk)
    · exact (t.rep.le (act t p (point t (a 1) (a 2))) (point t (a 1) (a 3))).mp cap

instance edge_arith (t : Valid q g e s) : ℒₒᵣ-relation₃ (Edge t) := by
  have d : ℒₒᵣ-relation₃[V] (fun h S U => Column t h S ∧ Column t h U ∧
      ¬cmp q g e (coord t U 0) (coord t S h) ∧
      ∀ i j : V, i < j → j ≤ h → Position t S U i j) := by
    apply Definable.and
    · apply DefinableRel.comp (P := Column t) <;> infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := Column t) <;> infer_instance
    apply Definable.and
    · apply Definable.not
      apply DefinableRel₄.comp (P := cmp q)
      · infer_instance
      · infer_instance
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    apply Definable.all
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    apply DefinableRel₄.comp (P := Position t) <;> infer_instance
  refine d.of_iff ?_
  intro v
  constructor
  · intro a
    exact ⟨a.source,a.target,fun k => a.gap ((t.rep.le _ _).mp k),fun _ _ ij jh => a.at_pos ij jh⟩
  · rintro ⟨c,d,gap,b⟩
    exact ⟨c,d,fun k => gap ((t.rep.le _ _).mpr k),fun i j => b i j⟩

end Cardinals.Triples.Code.Internal
end
