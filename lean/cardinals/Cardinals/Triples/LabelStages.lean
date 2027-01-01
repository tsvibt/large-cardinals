module

public import Cardinals.Triples.InternalCommandsBound
public import Cardinals.Triples.SelectionSchedule

/-!
# A finite table computed in strata inside PA

The parameter w can include the full trial. The rule is an arbitrary
arithmetic predicate of w, the exact earlier table, and a candidate.
Only the set of candidates accepted from a given table must be bounded.
In particular no common bound on all future table sizes is needed.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.LabelsPA
open Language IsMapping
open Cardinals.Triples.Selection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]


/-- The first input to every operation is a trial code. -/
structure Scheme (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  stage : V → V → V
  passes : V → V → V → Prop
  stage_def : ℒₒᵣ-function₂ stage
  passes_def : ℒₒᵣ-relation₃ passes
  small : ∀ w S, ∃ B, ∀ p, passes w S p → p < B
  height : ∀ w, ∃ h, ∀ p, stage w p < h

namespace Scheme
variable (d : Scheme V) {w S T n : V}

def cut (w S n : V) : V :=
  Classical.epsilon (fun a : V => ∀ p, p ∈ a ↔ p ∈ S ∧ d.stage w p < n)

theorem mem_cut {p : V} : p ∈ d.cut w S n ↔ p ∈ S ∧ d.stage w p < n := by
  have := d.stage_def
  have ar : ℒₒᵣ-predicate[V] (fun i => i ∈ S ∧ d.stage w i < n) := by
    apply Definable.and
    · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
    apply DefinableRel.comp (P := (· < ·))
    · apply DefinableFunction₂.comp (F := d.stage) <;> infer_instance
    infer_instance
  obtain ⟨u,h⟩ := finite_part ar S
  have ex : ∃ a : V, ∀ i, i ∈ a ↔ i ∈ S ∧ d.stage w i < n :=
    ⟨u,fun i => (h i).trans ⟨And.right,fun h' => ⟨lt_of_mem h'.1,h'⟩⟩⟩
  exact Classical.epsilon_spec ex p

theorem cut_def : ℒₒᵣ-function₃ d.cut := by
  have := d.stage_def
  have ar : ℒₒᵣ-relation₄[V] (fun a w S n => ∀ p, p ∈ a ↔ p ∈ S ∧ d.stage w p < n) := by
    apply Definable.all
    apply Definable.biconditional
    · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
    apply DefinableRel.comp (P := (· < ·))
    · apply DefinableFunction₂.comp (F := d.stage) <;> infer_instance
    infer_instance
  refine ar.of_iff fun v => ?_
  change v 0 = d.cut (v 1) (v 2) (v 3) ↔ _
  constructor
  · intro eq p
    rw [eq,d.mem_cut]
  intro h
  exact mem_ext fun p => (h p).trans d.mem_cut.symm

def Done (w n S : V) :=
  ∀ p, p ∈ S ↔ d.stage w p < n ∧ d.passes w (d.cut w S (d.stage w p)) p

theorem done_def : ℒₒᵣ-relation₃ d.Done := by
  have ds := d.stage_def
  have dp := d.passes_def
  have dc := d.cut_def
  unfold Done
  apply Definable.all
  apply Definable.biconditional
  · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := (· < ·))
    · apply DefinableFunction₂.comp (F := d.stage) <;> infer_instance
    infer_instance
  apply DefinableRel₃.comp (P := d.passes)
  · infer_instance
  · apply DefinableFunction₃.comp (F := d.cut)
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := d.stage) <;> infer_instance
  infer_instance

theorem advance (old : d.Done w n S) : ∃ T, d.Done w (n+1) T := by
  have ds := d.stage_def
  have dp := d.passes_def
  have ar : ℒₒᵣ-predicate[V] (fun p => d.stage w p = n ∧ d.passes w S p) := by
    apply Definable.and
    · apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₂.comp (F := d.stage) <;> infer_instance
      infer_instance
    apply DefinableRel₃.comp (P := d.passes) <;> infer_instance
  obtain ⟨B,hB⟩ := d.small w S
  obtain ⟨U,add⟩ := finite_part ar B
  have step (p : V) : p ∈ S ∪ U ↔ p ∈ S ∨ d.stage w p = n ∧ d.passes w S p := by
    rw [mem_cup_iff,add]
    exact or_congr Iff.rfl ⟨And.right,fun h => ⟨hB p h.2,h⟩⟩
  have same (i : V) (hi : i ≤ n) : d.cut w (S ∪ U) i = d.cut w S i := by
    apply mem_ext
    intro p
    rw [d.mem_cut,d.mem_cut,step]
    exact ⟨fun h => ⟨h.1.resolve_right (fun e => (h.2.trans_le hi).ne e.1),h.2⟩,
      fun h => ⟨.inl h.1,h.2⟩⟩
  have full : d.cut w S n = S := mem_ext fun p =>
    d.mem_cut.trans ⟨And.left,fun h => ⟨h,((old p).mp h).1⟩⟩
  refine ⟨S ∪ U,fun p => ?_⟩
  rw [step,old p,lt_succ_iff_le]
  constructor
  · rintro (⟨lt,yes⟩ | ⟨eq,yes⟩)
    · exact ⟨lt.le,by rwa [same _ lt.le]⟩
    exact ⟨eq.le,by rwa [eq,same _ le_rfl,full]⟩
  rintro ⟨le,yes⟩
  rw [same _ le] at yes
  rcases le.lt_or_eq with lt | eq
  · exact .inl ⟨lt,yes⟩
  rw [eq,full] at yes
  exact .inr ⟨eq,yes⟩

theorem initial (w : V) : ∀ n, ∃ S, d.Done w n S := by
  have := d.done_def
  refine Descent.induction ?_ ⟨∅,fun p => by simp⟩ ?_
  · apply Definable.exs
    apply DefinableRel₃.comp (P := d.Done) <;> infer_instance
  rintro n ⟨S,h⟩
  exact d.advance h

def Complete (w S : V) :=
  ∀ p, p ∈ S ↔ d.passes w (d.cut w S (d.stage w p)) p

theorem complete_def : ℒₒᵣ-relation d.Complete := by
  have ds := d.stage_def
  have dp := d.passes_def
  have dc := d.cut_def
  unfold Complete
  apply Definable.all
  apply Definable.biconditional
  · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
  apply DefinableRel₃.comp (P := d.passes)
  · infer_instance
  · apply DefinableFunction₃.comp (F := d.cut)
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := d.stage) <;> infer_instance
  infer_instance

theorem exists_complete (w : V) : ∃ S, d.Complete w S := by
  obtain ⟨h,high⟩ := d.height w
  obtain ⟨a,ha⟩ := d.initial w h
  exact ⟨a,fun p => (ha p).trans (and_iff_right (high p))⟩

theorem unique (hs : d.Complete w S) (ht : d.Complete w T) : S = T := by
  have ds := d.stage_def
  have ar : ℒₒᵣ-predicate[V] (fun i =>
      ∀ p, d.stage w p < i → (p ∈ S ↔ p ∈ T)) := by
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·))
      · apply DefinableFunction₂.comp (F := d.stage) <;> infer_instance
      infer_instance
    apply Definable.biconditional <;> apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
  have agree := Descent.induction ar (by simp) (by
    intro i ih p hi
    have cutEq : d.cut w S (d.stage w p) = d.cut w T (d.stage w p) := by
      apply mem_ext
      intro a
      rw [d.mem_cut,d.mem_cut]
      exact ⟨fun h => ⟨(ih _ (h.2.trans_le (lt_succ_iff_le.mp hi))).mp h.1,h.2⟩,
        fun h => ⟨(ih _ (h.2.trans_le (lt_succ_iff_le.mp hi))).mpr h.1,h.2⟩⟩
    rw [hs p,ht p,cutEq])
  exact mem_ext fun p => agree _ p (lt_add_one _)

def table (w : V) : V := Classical.epsilon (d.Complete w)

theorem correct (w : V) : d.Complete w (d.table w) :=
  Classical.epsilon_spec (d.exists_complete w)

theorem table_def : ℒₒᵣ-function₁ d.table := by
  have := d.complete_def
  have ar : ℒₒᵣ-relation[V] (fun S w => d.Complete w S) := by
    apply DefinableRel.comp (P := d.Complete) <;> infer_instance
  exact ar.of_iff fun v => show v 0 = d.table (v 1) ↔ d.Complete (v 1) (v 0) from
    ⟨fun e => e.symm ▸ d.correct _,fun h => d.unique h (d.correct _)⟩

end Scheme

end Cardinals.Triples.Code.Internal.LabelsPA
end
