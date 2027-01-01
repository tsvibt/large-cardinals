module

public import Cardinals.Triples.OneColumnFresh

/-!
# F implies the one-column principle over PA

At step k only the inequality bₖ ≤ S[lastMark n k] is retained for
the bound. The next fresh row places its first image strictly above
this mark and its second image of bₖ strictly below the next reserve.
The same S is used from the first step to the last.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.OneColumn
open Code Code.Internal IsMapping Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {g e s S n B k m : V}

instance play_arith (g e s S n : V) : ℒₒᵣ-relation (play g e s S n) :=
  Definable.substitution (l := 2)
    (f := ![fun _ => g,fun _ => e,fun _ => s,fun _ => S,fun _ => n,(· 0),(· 1)])
    (show Language.Definable ℒₒᵣ (fun v : Fin 7 → V => play (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
      from FFL.FirstOrder.Defined.to_definable ⟨play_defined.df⟩)
    (by simp only [Fin.forall_fin_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Fin.forall_fin_zero,and_true]
        exact ⟨.const _,.const _,.const _,.const _,.const _,.projection _,.projection _⟩)

theorem append (old : play g e s S n B k) {x : V} (hx : x ∈ s)
    (ok : move g e s S n x (zget B k)) :
    ∃ D, play g e s S n D (k+1) ∧ zget D (k+1) = op g x (op g x (zget B k)) := by
  obtain ⟨z,one⟩ := constant_array (op g x (op g x (zget B k))) 1
  obtain ⟨D,left,right⟩ := append_letters B (k+1) z 1
  have last := (right 0 _root_.zero_lt_one).trans (one 0 _root_.zero_lt_one)
  rw [add_zero] at last
  have saved (i) (hi : i ≤ k) := left i (le_iff_lt_succ.mp hi)
  refine ⟨D,⟨(saved _ zero_le).trans old.1,?_⟩,last⟩
  intro i hi
  have le := lt_succ_iff_le.mp hi
  rw [saved i le]
  rcases le.lt_or_eq with lt | rfl
  · rw [saved _ (lt_iff_succ_le.mp lt)]
    exact old.2 i lt
  exact ⟨x,hx,ok,last⟩

/-- The mark budget for k moves on n+1 fixed levels. -/
def partialPlay (g e s S n k : V) :=
  ∃ B, play g e s S n B k ∧ zget B k ∈ s ∧
    cmp false g e (zget B k) (zget S (lastMark n k))

theorem partial_arith (g e s S n : V) : ℒₒᵣ-predicate (partialPlay g e s S n) := by
  unfold partialPlay
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel.comp (P := play g e s S n) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    infer_instance
  apply DefinableRel₄.comp (P := cmp false)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  apply DefinableFunction₂.comp (F := zget)
  · infer_instance
  apply DefinableFunction₁.comp (F := lastMark n); infer_instance

theorem step (d : Data false g e s S m) (enough : lastMark n (k+1) < m)
    (old : partialPlay g e s S n k) : partialPlay g e s S n (k+1) := by
  obtain ⟨B,prior,hb,bound⟩ := old
  let b : Labels s := ⟨zget B k,hb⟩
  have guard := (lastMark_lt n k).trans enough
  have start : d.1.table.le b (point d.1 S (lastMark n k)) := by
    apply (d.1.rep.le b _).mp
    rwa [(marked_column d guard).val le_rfl]
  have gap : n < lastMark n k+1 := le_iff_lt_succ.mp le_self_add
  rw [← lastMark_step] at enough
  obtain ⟨A,p⟩ := marked_setup d gap enough
  obtain ⟨x,tie,rows,above,second⟩ := fresh p
  have low := d.1.table.lt_of_le_of_lt start
    (p.col.strict (lt_add_one _) (Setup.bound _ _))
  have sep := d.1.table.lt_of_lt_of_le low above
  have endlt := second b low
  have survives := d.1.table.ne_of_lt endlt
  have legal : move g e s S n x b := by
    unfold move starts
    rw [← p.source.val zero_le]
    refine ⟨(d.1.rep.tied _ _).mpr tie,fun h => sep ?_,fun h => ?_,rows⟩
    · exact (d.1.rep.le (d.1.table.op x _) b).mp h
    exact (d.1.table.lt_e_iff _).mpr survives
      ((d.1.rep.le d.1.table.e (d.1.table.op x (d.1.table.op x b))).mp h)
  obtain ⟨D,next,last⟩ := append prior x.property legal
  refine ⟨D,next,?_,?_⟩
  · rw [last]
    exact (d.1.table.op x (d.1.table.op x b)).property
  rw [last,← lastMark_step,← p.col.val le_rfl]
  exact (d.1.rep.le (d.1.table.op x (d.1.table.op x b)) _).mpr (d.1.table.le_of_lt endlt)

theorem plays (d : Data false g e s S m) (n : V) :
    ∀ k, lastMark n k < m → partialPlay g e s S n k := by
  refine Descent.induction ?_ ?_ ?_
  · apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·))
      · apply DefinableFunction₁.comp (F := lastMark n); infer_instance
      infer_instance
    exact partial_arith g e s S n
  · intro enough
    rw [show lastMark n 0 = n by simp [lastMark]] at enough
    obtain ⟨B,hB⟩ := constant_array (zget S n) 1
    have eB := hB 0 _root_.zero_lt_one
    refine ⟨B,⟨eB,by simp⟩,?_,?_⟩
    · rw [eB]
      exact (d.2.1.1 _ enough).1
    rw [eB,show lastMark n 0 = n by simp [lastMark]]
    exact (d.1.2.1 _ (d.2.1.1 _ enough).1).2.2
  intro k ih enough
  exact step d enough (ih ((lastMark_lt n k).trans enough))

theorem of_data (d : Data false g e s S m) (enough : lastMark n n < m) :
    ∃ B, certificate g e s S n B := by
  obtain ⟨B,play,_⟩ := plays d n n enough
  have size : n+1 ≤ m := lt_iff_succ_le.mp (lt_of_le_of_lt le_self_add enough)
  exact ⟨B,d.1,⟨fun i hi => d.2.1.1 i (hi.trans_le size),
    fun i hi j hj => d.2.1.2 i (hi.trans_le size) j (hj.trans_le size)⟩,play⟩

/-- The operation, identity, carrier and marks codes are unchanged.
Only the bound array might increase the witness bound. -/
theorem from_check (n : V) {w : V} (hw : Check false (lastMark n n + 1) w) :
    ∃ B, check n (w+B+1) := by
  obtain ⟨g,hg,e,he,s,hs,S,hS,d⟩ := hw
  obtain ⟨B,hB⟩ := of_data d (lt_add_one _)
  have lt : w < w+B+1 := le_iff_lt_succ.mp le_self_add
  exact ⟨B,.inr ⟨g,hg.trans lt,e,he.trans lt,s,hs.trans lt,S,hS.trans lt,
    B,le_iff_lt_succ.mp le_add_self,hB⟩⟩

theorem f_implies_c : 𝗣𝗔 ⊢ F 🡒 C := by
  apply Arithmetic.complete.{0}
  intro M _ _
  apply Semantics.Imp.models_imply.mpr
  rw [F,Code.sentence_iff,OneColumn.sentence_iff]
  intro h n
  obtain ⟨_,hw⟩ := h (lastMark n n+1)
  obtain ⟨B,ok⟩ := from_check n hw
  exact ⟨_,ok⟩

end Cardinals.Triples.OneColumn
end
