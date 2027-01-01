module

public import Cardinals.Triples.OneColumn

/-!
# From repeated moves to edges and double images

The one-column bounds form a separate array B. A move spends one
entry of this array, independent of how much of S is used. The
witness for an edge position is a word of length one.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.OneColumn
open Code Code.Internal IsMapping Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {g e s S n B k h : V} {t : Valid false g e s}

theorem edge_of_good (c : Column t n S) (x : Labels s)
    (sep : t.table.lt (point t S n) (t.table.op x (point t S 0)))
    (vis : t.table.op x (point t S n) ≠ t.table.e)
    (rows : good g e s S x n) :
    ∃ U, Shift t n x S U ∧ Edge t n S U := by
  obtain ⟨U,out⟩ := c.shift x
  refine ⟨U,out,c,out.column c vis,by rwa [out.read zero_le],?_⟩
  intro i j ij jn
  obtain ⟨y,matchRow⟩ := (good_iff c le_rfl x).mp rows i (ij.trans_le jn)
  obtain ⟨w,p,eq⟩ := single t y
  refine ⟨1,w,p,?_,?_,?_⟩
  · rw [eq]
    exact t.table.left_fix matchRow.1.2
  · intro k ki
    rw [eq,out.read (ki.trans (ij.le.trans jn))]
    exact matchRow.2.1 k ki
  rw [eq,out.read (ij.le.trans jn),out.read jn]
  exact t.table.le_trans matchRow.2.2 ((t.table.left_end x).le
    (c.mono (lt_iff_succ_le.mp ij) jn))

namespace certificate
variable (d : certificate g e s S n B)

theorem column : Column d.1 n S := by
  have mem (i) (hi : i ≤ n) := (d.2.1.1 i (le_iff_lt_succ.mp hi)).1
  constructor
  · intro i j ij jn le
    have c := (d.1.rep.le _ _).mpr le
    rw [point_val d.1 (mem _ jn),point_val d.1 (mem _ (ij.le.trans jn))] at c
    exact d.2.1.2 _ (le_iff_lt_succ.mp (ij.le.trans jn)) _ (le_iff_lt_succ.mp jn) ij c
  apply (d.1.table.lt_e_iff _).mp
  intro bad
  have c := (d.1.rep.le _ _).mpr bad
  rw [point_val d.1 (mem _ le_rfl)] at c
  exact (d.2.1.1 _ (lt_add_one n)).2 c

include d in
theorem bounds : ∀ i ≤ n, zget B i ∈ s ∧ ¬cmp false g e e (zget B i) ∧
    cmp false g e (zget S n) (zget B i) := by
  have ar : ℒₒᵣ-predicate[V] (fun i => i ≤ n → zget B i ∈ s ∧
      ¬cmp false g e e (zget B i) ∧ cmp false g e (zget S n) (zget B i)) := by
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := (· ∈ ·))
      · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
      infer_instance
    apply Definable.and
    · apply Definable.not
      apply DefinableRel₄.comp (P := cmp false)
      · infer_instance
      · infer_instance
      · infer_instance
      apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    apply DefinableRel₄.comp (P := cmp false)
    · infer_instance
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  refine Descent.induction ar ?_ ?_
  · intro _
    rw [d.2.2.1]
    obtain ⟨mem,vis⟩ := d.2.1.1 _ (lt_add_one n)
    exact ⟨mem,vis,(d.1.2.1 _ mem).2.2⟩
  intro i ih hi
  have lt := lt_iff_succ_le.mpr hi
  obtain ⟨x,hx,mv,eq⟩ := d.2.2.2 _ lt
  obtain ⟨mem,_,above⟩ := ih lt.le
  let a : Labels s := ⟨zget S n,d.column.mem le_rfl⟩
  let b : Labels s := ⟨zget B i,mem⟩
  let p : Labels s := ⟨x,hx⟩
  rw [eq]
  exact ⟨(d.1.table.op p (d.1.table.op p b)).property,mv.2.2.1,
    (d.1.rep.le a (d.1.table.op p (d.1.table.op p b))).mpr
      (d.1.table.le_trans ((d.1.rep.le a b).mp above)
        (d.1.table.le_trans (d.1.table.extensive _ _) (d.1.table.extensive _ _)))⟩

theorem visible (kn : k ≤ n) : point d.1 B k ≠ d.1.table.e := by
  apply (d.1.table.lt_e_iff _).mp
  intro bad
  have c := (d.1.rep.le _ _).mpr bad
  rw [point_val d.1 (d.bounds k kn).1] at c
  exact (d.bounds k kn).2.1 c

theorem first (hn : h ≤ n) : d.1.table.le (point d.1 S h) (point d.1 B 0) := by
  have eq : point d.1 B 0 = point d.1 S n := by
    apply Subtype.ext
    rw [point_val d.1 (d.bounds 0 zero_le).1,d.2.2.1,d.column.val le_rfl]
  rw [eq]
  exact d.column.mono hn le_rfl

/-- One principal label works for every input up to the old bound. -/
theorem allocate (hn : h ≤ n) (kn : k < n) :
    ∃ (x : Labels s) (U : V), d.1.table.tie x (point d.1 S 0) ∧
      Shift d.1 h x S U ∧ Edge d.1 h S U ∧
      ∀ y, d.1.table.le y (point d.1 B k) →
        d.1.table.le (d.1.table.op x (d.1.table.op x y)) (point d.1 B (k+1)) := by
  obtain ⟨p,hp,mv,eq⟩ := d.2.2.2 k kn
  let x : Labels s := ⟨p,hp⟩
  obtain ⟨mem,_,above⟩ := d.bounds k kn.le
  have top : d.1.table.le (point d.1 S n) (point d.1 B k) := by
    apply (d.1.rep.le _ _).mp
    rwa [d.column.val le_rfl,point_val _ mem]
  have sep : d.1.table.lt (point d.1 B k) (d.1.table.op x (point d.1 S 0)) := by
    intro bad
    have c := (d.1.rep.le _ _).mpr bad
    rw [d.1.rep.mul,d.column.val zero_le,point_val _ mem] at c
    exact mv.2.1 c
  have last : point d.1 B (k+1) = d.1.table.op x (d.1.table.op x (point d.1 B k)) := by
    apply Subtype.ext
    rw [point_val _ (d.bounds _ (lt_iff_succ_le.mp kn)).1,eq,d.1.rep.mul,d.1.rep.mul,
      point_val _ mem]
  have lim (y) (hy : d.1.table.le y (point d.1 B k)) :
      d.1.table.le (d.1.table.op x (d.1.table.op x y)) (point d.1 B (k+1)) := by
    rw [last]
    exact (d.1.table.left_end x).le ((d.1.table.left_end x).le hy)
  have vis := d.1.table.tie_ne_of_le (d.1.table.le_trans (d.1.table.extensive _ _) (lim _ top))
    (d.visible (lt_iff_succ_le.mp kn))
  obtain ⟨U,out,edge⟩ := edge_of_good d.column x (d.1.table.lt_of_le_of_lt top sep) vis mv.2.2.2
  refine ⟨x,U,?_,out.truncate hn,edge.truncate hn,lim⟩
  apply (d.1.rep.tied _ _).mp
  rw [d.column.val zero_le]
  exact mv.1

end certificate
end Cardinals.Triples.OneColumn
end
