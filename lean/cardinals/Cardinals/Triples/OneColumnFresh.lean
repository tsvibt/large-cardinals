module

public import Cardinals.Triples.OneColumnCodes
public import Cardinals.Triples.InternalSeeds

/-!
# Preserving actual replacement rows

The general edge predicate allows a word of arbitrary length at each
position. For the one-column question the old principal row itself
must work as the new replacement, and each earlier replacement must
survive. We put that stronger condition into the arithmetic induction.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.OneColumn
open Code Code.Internal IsMapping Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {g e s S a h i j m u : V} {t : Valid false g e s} {A x y : Labels s}

/-- The row y agrees on positions zero through i and stays below
the next image when applied to the last image in the prefix. -/
def Replaces (t : Valid false g e s) (S : V) (x y : Labels s) (i : V) :=
  t.table.tie y (point t S 0) ∧
    (∀ k ≤ i, t.table.tie (t.table.op y (point t S k)) (t.table.op x (point t S k))) ∧
    t.table.le (t.table.op y (t.table.op x (point t S i))) (t.table.op x (point t S (i+1)))

theorem Replaces.change (w : Replaces t S x y i) {z : Labels s}
    (agree : ∀ k ≤ i+1, t.table.tie (t.table.op x (point t S k)) (t.table.op z (point t S k))) :
    Replaces t S z y i :=
  ⟨w.1,fun k hk => t.table.tie_trans (w.2.1 k hk) (agree k (hk.trans (lt_add_one i).le)),
    t.table.le_trans ((t.table.left_end y).le (agree i (lt_add_one i).le).2)
      (t.table.le_trans w.2.2 (agree _ le_rfl).1)⟩

theorem good_iff (c : Column t h S) (ih : i ≤ h) (x : Labels s) :
    good g e s S x i ↔ ∀ j < i, ∃ y, Replaces t S x y j := by
  have view (j : V) (hj : j < i) (y : Labels s) :
      (starts g e S y ∧ (∀ k ≤ j, matchAt g e S x y k) ∧ reach g e S x y j) ↔
        Replaces t S x y j := by
    have jh := hj.le.trans ih
    have suc := (lt_iff_succ_le.mp hj).trans ih
    unfold starts matchAt reach Replaces
    apply and_congr
    · rw [← c.val zero_le]
      exact t.rep.tied y _
    apply and_congr
    · apply forall_congr'
      intro k
      apply forall_congr'
      intro hk
      rw [← c.val (hk.trans jh)]
      exact t.rep.tied (t.table.op y _) (t.table.op x _)
    rw [← c.val jh,← c.val suc]
    exact t.rep.le (t.table.op y (t.table.op x _)) (t.table.op x _)
  constructor
  · intro old j hj
    obtain ⟨y,hy,p⟩ := old j hj
    exact ⟨⟨y,hy⟩,(view j hj ⟨y,hy⟩).mp p⟩
  intro old j hj
  obtain ⟨y,p⟩ := old j hj
  exact ⟨y,y.property,(view j hj y).mpr p⟩

instance good_arith (g e s S : V) : ℒₒᵣ-relation (good g e s S) :=
  Definable.substitution (l := 2)
    (f := ![fun _ => g,fun _ => e,fun _ => s,fun _ => S,(· 0),(· 1)])
    (show Language.DefinableRel₆ ℒₒᵣ (M := V) good from
      FFL.FirstOrder.Defined.to_definable ⟨good_defined.df⟩)
    (by simp only [Fin.forall_fin_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Fin.forall_fin_zero,and_true]; exact ⟨.const _,.const _,.const _,.const _,.projection _,.projection _⟩)

/-- The auxiliary word is used to manufacture one row, namely its
image of A. Its letters never serve as replacement witnesses. -/
def Built (t : Valid false g e s) (S a h : V) (A : Labels s) (i : V) :=
  ∃ n w, ∃ p : ValidWord s w n, t.table.Fix (act t p) (point t S a) ∧
    t.table.le (act t p (point t S (reserve a h i))) (point t S (reserve a h 0)) ∧
      good g e s S (act t p A) i

theorem built_arith (t : Valid false g e s) (S a h : V) (A : Labels s) :
    ℒₒᵣ-predicate (Built t S a h A) := by
  have d : ℒₒᵣ-predicate[V] (fun i => ∃ n w, ValidWord s w n ∧
      (∀ j < n, cmp false g e (coord t S a) (zget w j)) ∧
      cmp false g e (run n g w (coord t S (reserve a h i))) (coord t S (reserve a h 0)) ∧
      good g e s S (run n g w A) i) := by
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
    apply DefinableRel.comp (P := good g e s S)
    · apply DefinableFunction₄.comp (F := run) <;> infer_instance
    infer_instance
  refine d.of_iff ?_
  intro v
  constructor
  · rintro ⟨n,w,p,fix,cap,rest⟩
    exact ⟨n,w,p,(act_fix_iff t p (point t S a)).mp fix,
      (t.rep.le (act t p (point t S (reserve a h v))) (point t S (reserve a h 0))).mpr cap,rest⟩
  · rintro ⟨n,w,p,high,cap,rest⟩
    exact ⟨n,w,p,act_fix t p high,
      (t.rep.le (act t p (point t S (reserve a h v))) (point t S (reserve a h 0))).mp cap,rest⟩

section
variable (p : Setup t S a h A)
include p

theorem advance (ih : i < h) (st : Built t S a h A i) : Built t S a h A (i+1) := by
  obtain ⟨n,w,f,fix,cap,old⟩ := st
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
  have stable (k) (ki : k ≤ i) :
      t.table.tie (t.table.op (act t f A) (point t S k)) (t.table.op (act t d A) (point t S k)) := by
    have kh := ki.trans ih.le
    apply t.table.tie_trans (Setup.step f fix (p.through kh))
    apply t.table.tie_symm
    apply t.table.tie_trans (Setup.step d next (p.through kh))
    rw [ed,Function.comp_apply]
    exact (act_end t f).tie (t.table.fix_below (earlier k ki))
  refine ⟨_,v,d,next,nextcap,(good_iff p.source succ _).mpr ?_⟩
  intro j hj
  rcases (lt_succ_iff_le.mp hj).lt_or_eq with lt | he
  · obtain ⟨y,ok⟩ := (good_iff p.source ih.le _).mp old j lt
    exact ⟨y,ok.change (fun k hk => stable k (hk.trans (lt_iff_succ_le.mp lt)))⟩
  subst j
  refine ⟨act t f A,p.head f fix,stable,?_⟩
  have nextcoord : t.table.tie (act t f (point t S (reserve a h (i+1)+1)))
      (t.table.op (act t d A) (point t S (i+1))) := by
    apply t.table.tie_symm
    apply t.table.tie_trans (Setup.step d next (p.through succ))
    rw [ed,Function.comp_apply]
    exact (act_end t f).tie (t.table.tie_trans
      ((t.table.left_end R).tie (t.table.tie_symm start)) hit)
  have vis := t.table.tie_ne_of_le
    (t.table.le_trans ((act_end t f).le (t.table.le_of_lt less)) cap) p.col.visible
  have lo := t.table.live_twice p.first p.live p.visible (p.through ih.le)
  have dm := p.col.strict (lt_of_le_of_lt (reserve_base a h (i+1)) mid) mtop
  have hi := (act_end t f).strict (t.table.lt_trans lo dm) vis
  exact t.table.le_trans ((t.table.left_end _).le (stable _ le_rfl).2)
    (t.table.le_trans (Setup.twice f fix (p.through ih.le)).1
      (t.table.le_trans (t.table.le_of_lt hi) nextcoord.1))

theorem build : ∀ i ≤ h, Built t S a h A i := by
  refine Descent.induction ?_ ?_ ?_
  · apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    exact built_arith t S a h A
  · intro _
    obtain ⟨u,w,eq⟩ := empty t
    refine ⟨0,u,w,?_,?_,by simp [good]⟩
    · rw [eq]
      exact fun _ _ => t.table.tie_refl _
    rw [eq]
    exact t.table.le_refl _
  intro i ih step
  have lt := lt_iff_succ_le.mpr step
  exact advance p lt (ih lt.le)

theorem fresh :
    ∃ x : Labels s, t.table.tie x (point t S 0) ∧ good g e s S x h ∧
      t.table.le (point t S a) (t.table.op x (point t S 0)) ∧
      ∀ y, t.table.lt y (point t S a) →
        t.table.lt (t.table.op x (t.table.op x y)) (point t S (reserve a h 0)) := by
  obtain ⟨m,u,w,fix,cap,rows⟩ := build p h le_rfl
  refine ⟨_,p.head w fix,rows,t.table.le_trans (t.table.three_steps p.first).1.2
    (t.table.le_trans (extensive t w _) (Setup.step w fix (p.through zero_le)).2),?_⟩
  intro y hy
  have lo := t.table.live_twice p.first p.live p.visible hy
  rw [show reserve a h h = a+3 by simp [reserve]] at cap
  have hi := (act_end t w).strict lo (t.table.tie_ne_of_le cap p.col.visible)
  exact t.table.lt_of_le_of_lt (Setup.twice w fix hy).1 (t.table.lt_of_lt_of_le hi cap)

end

end Cardinals.Triples.OneColumn
end
