module

public import Cardinals.Triples.SelectMarks
public import Cardinals.Triples.CapLocal

/-!
# Arithmetic recognition of the full pair of cutoffs
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

def anchored (o T a d : V) :=
  GroundCode.column o (ht o) (start o) ∧ ∃ S O U p k f,
    liveCol o S ∧ GroundCode.edge o (ht o) S O ∧ GroundCode.edge o (ht o) O T ∧
    GroundCode.edge o (ht o) U T ∧ permitted o k f ∧
    Fixes (worldOf o) (code (worldOf o) k f) (GroundCode.entry o S 0) ∧ reachesCol o k f O U ∧
    member o (GroundCode.entry o O 0) p ∧ marksAt o T S a ∧ marksAt o T O d ∧
    a = send o (code (worldOf o) 0 0) O T p ∧ d = send o (code (worldOf o) k f) O T p

instance anchored_def : ℒₒᵣ-relation₄[V] anchored := by
  unfold anchored
  apply Definable.and
  · apply DefinableRel₃.comp (P := GroundCode.column)
    · infer_instance
    · apply DefinableFunction₁.comp (F := ht); infer_instance
    apply DefinableFunction₁.comp (F := start); infer_instance
  iterate 6 apply Definable.exs
  apply Definable.and
  · apply DefinableRel.comp (P := liveCol) <;> infer_instance
  iterate 3
    apply Definable.and
    · apply DefinableRel₄.comp (P := GroundCode.edge)
      · infer_instance
      · apply DefinableFunction₁.comp (F := ht); infer_instance
      all_goals infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := permitted) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := Fixes)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · apply DefinableFunction₃.comp (F := code)
      · apply DefinableFunction₁.comp (F := worldOf); infer_instance
      all_goals infer_instance
    apply DefinableFunction₃.comp (F := GroundCode.entry) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₅.comp (P := reachesCol) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := member)
    · infer_instance
    · apply DefinableFunction₃.comp (F := GroundCode.entry) <;> infer_instance
    infer_instance
  iterate 2
    apply Definable.and
    · apply DefinableRel₄.comp (P := marksAt) <;> infer_instance
  apply Definable.and
  all_goals
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₅.comp (F := send)
    · infer_instance
    · apply DefinableFunction₃.comp (F := code)
      · apply DefinableFunction₁.comp (F := worldOf); infer_instance
      all_goals infer_instance
    all_goals infer_instance

variable (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
variable (t : Valid false (graph (worldOf o)) (unit (worldOf o)) (carrier (worldOf o)))
variable (hb : (point t (start o) (ht o)).val = base (worldOf o)) (hi : 5+1 ≤ ht o)

theorem anchored_iff (T a d : V) :
    anchored o T a d ↔ Window.Paired (trial R ar t hb hi) T a d := by
  rw [← Window.paired_iff]
  simp only [anchored,GroundCode.column_iff t,liveCol_iff t,GroundCode.edge_iff t,
    permitted,reachesCol,member_iff t hb,marksAt_iff R ar t hb hi,send,GroundCode.entry_eq t]
  rfl

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
