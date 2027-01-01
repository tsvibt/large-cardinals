module

public import Cardinals.Triples.InternalChains

/-!
# Compression of an internally coded chain

L2 and L4 of the lower report. Compression requires visibility only
through the selected coordinate of the last column. The surviving
configuration is carried by an internal word, even when the height,
the number of edges or the word lengths are nonstandard.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {q : Bool} {g e s H h l i S U W D X B u m : V}
    {t : Valid q g e s} {p : Labels s}

/-- The end column may disappear above i+1 under the outside word. -/
theorem Edge.pullback (b : Edge t h X W) (last : Edge t h D W)
    (ih : i < h) (f : ValidWord s u m) (live : act t f (point t W (i+1)) ≠ t.table.e) :
    ∃ n w, ∃ r : ValidWord s w n, t.table.Fix (act t r) (point t X 0) ∧
      (∀ j ≤ i, t.table.tie (act t f (act t r (point t X j))) (act t f (point t W j))) ∧
      t.table.lt (act t f (act t r (point t D h))) (act t f (point t W (i+1))) := by
  obtain ⟨n,w,r,fix,eq,cap⟩ := b.at_pos (lt_add_one i) (lt_iff_succ_le.mp ih)
  have mid := t.table.le_trans ((act_end t r).le (b.target.mono zero_le ih.le)) cap
  have small := t.table.tie_ne_of_le ((act_end t f).le mid) live
  have low := ((act_end t f).comp (act_end t r)).strict last.gap small
  exact ⟨n,w,r,fix,fun j ji => (act_end t f).tie (eq j ji),
    t.table.lt_of_lt_of_le low ((act_end t f).le mid)⟩

theorem Chain.unsnoc (a : Chain t h (l+1) U W) :
    ∃ D, Chain t h l U D ∧ Edge t h D W := by
  obtain ⟨D,front,⟨C,d,rfl,rfl⟩⟩ := a.split_add
  exact ⟨_,front,d.2 0 1 _root_.zero_lt_one le_rfl⟩

theorem Chain.edge (a : Chain t h (l+1) U W) : Edge t h U W := by
  obtain ⟨_,b,c⟩ := a.split
  exact c.next b

/-- The three image columns have simultaneous arithmetic codes. Coordinates
outside the occupied interval are immaterial. -/
def Carried (t : Valid q g e s) (h l S : V) (p : Labels s) (U W : V)
    (F : Labels s → Labels s) : Prop :=
  ∃ S' U' W', Pair t h l S' (F p) U' W' ∧
    (∀ j ≤ h, point t S' j = F (point t S j)) ∧
    (∀ j ≤ h, point t U' j = F (point t U j)) ∧
    (∀ j ≤ h, point t W' j = F (point t W j))

theorem Pair.carried (pair : Pair t h l S p U W) (f : ValidWord s u m)
    (live : act t f (point t W h) ≠ t.table.e) :
    Carried t h l S p U W (act t f) := pair.image f live

theorem Pair.pullback (pair : Pair t h (l+1) S p U W) (b : Edge t h X W)
    (ih : i < h) (f : ValidWord s u m) (live : act t f (point t W (i+1)) ≠ t.table.e) :
    ∃ D n w, ∃ r : ValidWord s w n, Chain t h l U D ∧ Edge t h D W ∧
      t.table.Fix (act t r) (point t X 0) ∧
      (∀ j ≤ i, t.table.tie (act t f (act t r (point t X j))) (act t f (point t W j))) ∧
      t.table.lt (act t f (act t r (point t D h))) (act t f (point t W (i+1))) ∧
      Carried t h l S p U D (act t f ∘ act t r) := by
  obtain ⟨ok,tie,O,P,o,d,a,c,k,chain⟩ := pair
  obtain ⟨D,short,last⟩ := chain.unsnoc
  obtain ⟨n,w,r,fix,eq,bound⟩ := b.pullback last ih f live
  have shorter : Pair t h l S p U D := ⟨ok,tie,O,P,o,d,a,c,k,short⟩
  obtain ⟨v,y,ey⟩ := comp t r f
  refine ⟨D,n,w,r,short,last,fix,eq,bound,?_⟩
  rw [← ey]
  exact shorter.carried y (by rw [ey]; exact t.table.ne_of_lt bound)

/-- L2. Use the witness sourced at the current column. -/
theorem Pair.compress (pair : Pair t h (l+1) S p U W)
    (ih : i < h) (f : ValidWord s u m) (live : act t f (point t W (i+1)) ≠ t.table.e) :
    ∃ D n w, ∃ r : ValidWord s w n, Chain t h l U D ∧ Edge t h D W ∧
      t.table.Fix (act t r) (point t U 0) ∧
      (∀ j ≤ i, t.table.tie (act t f (act t r (point t U j))) (act t f (point t W j))) ∧
      t.table.lt (act t f (act t r (point t D h))) (act t f (point t W (i+1))) ∧
      Carried t h l S p U D (act t f ∘ act t r) := by
  have chain : Chain t h (l+1) U W := by
    obtain ⟨_,_,_,_,_,_,_,_,_,d⟩ := pair
    exact d
  exact pair.pullback chain.edge ih f live

/-- The earlier column is the source of the position witness. This form
allows a prefix length chosen in the model. -/
theorem Pair.copy_at (pair : Pair t h (l+1) S p U W) (ih : i < h) :
    ∃ D n w, ∃ r : ValidWord s w n, Chain t h l U D ∧ Edge t h D W ∧
      t.table.Fix (act t r) (t.table.op p (point t S 0)) ∧
      (∀ j ≤ h, t.table.tie (act t r (point t S j)) (point t S j)) ∧
      (∀ j ≤ i, t.table.tie (act t r (t.table.op p (point t S j))) (point t W j)) ∧
      t.table.lt (act t r (point t D h)) (point t W (i+1)) ∧
      Carried t h l S p U D (act t r) := by
  obtain ⟨O,shift,old,b⟩ : ∃ O, Shift t h p S O ∧ Edge t h S O ∧ Edge t h O W := by
    obtain ⟨_,_,O,_,o,_,a,c,_,chain⟩ := pair
    exact ⟨O,o,a,chain.next c⟩
  obtain ⟨u,f,ef⟩ := empty t
  have live : act t f (point t W (i+1)) ≠ t.table.e := by
    rw [ef]
    exact (b.target.truncate (lt_iff_succ_le.mp ih)).visible
  obtain ⟨D,n,w,r,front,last,fix,eq,bound,carried⟩ := pair.pullback b ih f live
  rw [ef, Function.id_comp] at carried
  rw [ef] at eq bound
  refine ⟨D,n,w,r,front,last,?_,fun j jh => fix _ (old.sep jh zero_le),?_,bound,carried⟩
  · rw [← shift.read zero_le]
    exact fix
  · intro j ji
    rw [← shift.read (ji.trans ih.le)]
    exact eq j ji

/-- L4 at position seven. All six coordinates and the cutoff are
matched while the target of the pair moves with the word. -/
theorem Pair.copy_geometry (pair : Pair t h (l+1) S p U W) (height : 7 ≤ h) :
    ∃ D n w, ∃ r : ValidWord s w n, Chain t h l U D ∧ Edge t h D W ∧
      t.table.Fix (act t r) (t.table.op p (point t S 0)) ∧
      (∀ j ≤ h, t.table.tie (act t r (point t S j)) (point t S j)) ∧
      (∀ j ≤ 6, t.table.tie (act t r (t.table.op p (point t S j))) (point t W j)) ∧
      t.table.lt (act t r (point t D h)) (point t W 7) ∧
      Carried t h l S p U D (act t r) := by
  rw [show (7 : V) = 6+1 by norm_num] at height ⊢
  exact pair.copy_at (lt_iff_succ_le.mpr height)

/-- The copy also preserves availability in the original trial. The new
endpoint can move and remains strictly below the designated coordinate. -/
theorem Pair.copy_available (pair : Pair t h (l+1) S p U W) (ih : i < h)
    (base : Column t H B) (a : Available t H h B S) :
    ∃ n w, ∃ r : ValidWord s w n, ∃ S' U' D',
      Available t H h B S' ∧ Pair t h l S' (act t r p) U' D' ∧
      (∀ j ≤ h, t.table.tie (point t S' j) (point t S j)) ∧
      (∀ j ≤ i, t.table.tie (t.table.op (act t r p) (point t S' j)) (point t W j)) ∧
      (∀ j ≤ h, point t U' j = act t r (point t U j)) ∧
      t.table.lt (point t D' h) (point t W (i+1)) := by
  obtain ⟨D,n,w,r,_,_,fix,held,matched,bound,S',U',D',p',source,current,last⟩ :=
    pair.copy_at ih
  have above : t.table.lt (point t S 0) (t.table.op p (point t S 0)) := by
    obtain ⟨_,_,_,_,f,_,b,_⟩ := pair
    rw [← f.read zero_le]
    exact b.sep zero_le zero_le
  have fixed (x) (hx : t.table.le x (point t B H)) :=
    fix x (t.table.lt_of_le_of_lt hx (t.table.lt_trans a.start above))
  have alive := t.table.tie_ne (held h le_rfl) a.edge.target.visible
  refine ⟨n,w,r,S',U',D',a.image base r fixed source alive,p',?_,?_,current,?_⟩
  · intro j jh
    rw [source j jh]
    exact held j jh
  · intro j ji
    rw [source j (ji.trans ih.le), ← (act_end t r).map_op]
    exact matched j ji
  · rw [last h le_rfl]
    exact bound

open Language

/-- Arithmetic description of the movement of a single coded column. -/
def Moves (t : Valid q g e s) (h m u S D : V) : Prop :=
  ∀ j ≤ h, coord t D j = run m g u (coord t S j)

theorem moves_iff (t : Valid q g e s) (f : ValidWord s u m) (h S D : V) :
    Moves t h m u S D ↔ Image t h f S D :=
  ⟨fun b j jh => Subtype.ext (b j jh), fun b j jh => congrArg Subtype.val (b j jh)⟩

instance moves_arith (t : Valid q g e s) (h : V) : ℒₒᵣ-relation₄ (Moves t h) := by
  unfold Moves
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
  apply DefinableFunction₄.comp (F := run)
  · infer_instance
  · infer_instance
  · infer_instance
  · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance

/-- For a given configuration the predicate on candidate word lengths
and word codes is definable in the language of arithmetic. -/
theorem carried_arith (t : Valid q g e s) (h l S : V) (p : Labels s) (U W : V) :
    ℒₒᵣ-relation[V] (fun n w => ∃ r : ValidWord s w n, Carried t h l S p U W (act t r)) := by
  have localPair : ℒₒᵣ-relation₄ (Pair t h l) :=
    Definable.substitution (l := 4)
      (f := ![fun _ => h, fun _ => l, (· 0), (· 1), (· 2), (· 3)]) (pair_arith t)
      (by simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.forall_fin_zero, and_true]; exact ⟨.const _, .const _, .projection _, .projection _,
          .projection _, .projection _⟩)
  have d : ℒₒᵣ-relation[V] (fun n w => ValidWord s w n ∧ ∃ S' U' W',
      Pair t h l S' (run n g w p) U' W' ∧ Moves t h n w S S' ∧
        Moves t h n w U U' ∧ Moves t h n w W W') := by
    apply Definable.and
    · apply DefinableRel₃.comp (P := ValidWord) <;> infer_instance
    apply Definable.exs
    apply Definable.exs
    apply Definable.exs
    apply Definable.and
    · apply DefinableRel₄.comp (P := Pair t h l)
      · infer_instance
      · apply DefinableFunction₄.comp (F := run) <;> infer_instance
      · infer_instance
      · infer_instance
    apply Definable.and
    · apply DefinableRel₄.comp (P := Moves t h) <;> infer_instance
    apply Definable.and
    · apply DefinableRel₄.comp (P := Moves t h) <;> infer_instance
    apply DefinableRel₄.comp (P := Moves t h) <;> infer_instance
  refine d.of_iff ?_
  intro v
  constructor
  · rintro ⟨r,A,C,D,p',a,c,b⟩
    exact ⟨r,A,C,D,p',(moves_iff t r _ _ _).mpr a,(moves_iff t r _ _ _).mpr c,
      (moves_iff t r _ _ _).mpr b⟩
  · rintro ⟨r,A,C,D,p',a,c,b⟩
    exact ⟨r,A,C,D,p',(moves_iff t r _ _ _).mp a,(moves_iff t r _ _ _).mp c,
      (moves_iff t r _ _ _).mp b⟩

end Cardinals.Triples.Code.Internal
end
