module

public import Cardinals.Triples.LabelTimes

/-!
# Bounding the value of a present number

The bit set of the strict predecessors of a point is bounded by the
carrier code. It increases strictly along the support chain, regardless
of the choice of representatives of tied levels.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.LabelsPA
open Language IsMapping
open Cardinals.Triples.Selection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]


namespace Ground

variable {w x y i H B n : V}

def segment (w x : V) : V :=
  Classical.epsilon (fun a : V => ∀ i, i ∈ a ↔ i ∈ carrier w ∧ ¬leq w x i)

theorem mem_segment : i ∈ segment w x ↔ i ∈ carrier w ∧ ¬leq w x i := by
  have ar : ℒₒᵣ-predicate[V] (fun i => i ∈ carrier w ∧ ¬leq w x i) := by
    apply Definable.and
    · apply DefinableRel.comp (P := (· ∈ ·))
      · infer_instance
      apply DefinableFunction₁.comp (F := carrier); infer_instance
    apply Definable.not
    apply DefinableRel₃.comp (P := leq) <;> infer_instance
  obtain ⟨a,h⟩ := finite_part ar (carrier w)
  have ex : ∃ a : V, ∀ i, i ∈ a ↔ i ∈ carrier w ∧ ¬leq w x i :=
    ⟨a,fun i => (h i).trans ⟨And.right,fun p => ⟨lt_of_mem p.1,p⟩⟩⟩
  exact Classical.epsilon_spec ex i

instance segment_def : ℒₒᵣ-function₂[V] segment := by
  have ar : ℒₒᵣ-relation₃[V] (fun a w x =>
      ∀ i, i ∈ a ↔ i ∈ carrier w ∧ ¬leq w x i) := by
    apply Definable.all
    apply Definable.biconditional
    · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := (· ∈ ·))
      · infer_instance
      apply DefinableFunction₁.comp (F := carrier); infer_instance
    apply Definable.not
    apply DefinableRel₃.comp (P := leq) <;> infer_instance
  refine ar.of_iff fun v => ?_
  change v 0 = segment (v 1) (v 2) ↔ _
  constructor
  · intro eq i
    rw [eq,mem_segment]
  intro h
  exact mem_ext fun i => (h i).trans mem_segment.symm

variable (t : Valid false (graph w) (unit w) (carrier w))

include t in
theorem segment_lt (hx : x ∈ carrier w) (hy : y ∈ carrier w) (lt : ¬leq w y x) :
    segment w x < segment w y := by
  have le := (t.2.2.1 _ hx _ hy).2.resolve_right lt
  have sub : segment w x ≤ segment w y := by
    apply le_of_subset
    intro i hi
    obtain ⟨mem,low⟩ := mem_segment.mp hi
    exact mem_segment.mpr ⟨mem,fun e => low (before_trans t hx hy mem le e)⟩
  apply sub.lt_of_ne
  intro eq
  have bad : x ∈ segment w x := eq.symm ▸ (show x ∈ segment w y from mem_segment.mpr ⟨hx,lt⟩)
  exact (mem_segment.mp bad).2 (t.2.1 _ hx).2.2

theorem present_bound (p : Present t H B x n) (hx : x ∈ carrier w) : n ≤ carrier w := by
  have ar : ℒₒᵣ-predicate[V] (fun n => ∀ x ∈ carrier w,
      Present t H B x n → n ≤ segment w x) := by
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ∈ ·))
      · infer_instance
      apply DefinableFunction₁.comp (F := carrier); infer_instance
    apply Definable.imp
    · apply DefinableRel₃.comp (P := Present t H) <;> infer_instance
    apply DefinableRel.comp (P := (· ≤ ·))
    · infer_instance
    apply DefinableFunction₂.comp (F := segment) <;> infer_instance
  have ind := Descent.induction ar (by simp) (by
    intro j ih y hy haveNum
    let Y : Labels (carrier w) := ⟨y,hy⟩
    obtain ⟨U,path,lt⟩ := (present_iff t H B (j+1) Y).mp haveNum
    obtain ⟨D,prev,tail⟩ := path.split_add
    have finalStep : Chain t (H-1) (0+1) D U := by simpa using tail
    obtain ⟨E,edge,rest⟩ := finalStep.split
    have low := t.table.lt_of_lt_of_le (edge.sep le_rfl le_rfl) rest.end_le
    have seen := (present_iff t H B j (point t U (H-1))).mpr ⟨D,prev,low⟩
    have small := segment_lt t (point t U (H-1)).property hy
      (fun e => lt ((t.rep.le Y (point t U (H-1))).mp e))
    exact lt_iff_succ_le.mp (lt_of_le_of_lt (ih _ (point t U (H-1)).property seen) small))
  exact (ind n x hx p).trans (le_of_subset fun _ h => (mem_segment.mp h).1)

end Ground

end Cardinals.Triples.Code.Internal.LabelsPA
end
