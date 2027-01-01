module

public import Cardinals.Triples.CapMarker
public import Cardinals.Triples.RawCondition

/-!
# Recognizing moving cutoff markers uniformly in the coded trial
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

def reachesCol (o k f O U : V) :=
  ∀ i ≤ ht o, level (worldOf o)
    (run k (graph (worldOf o)) f (GroundCode.entry o O i)) (GroundCode.entry o U i)

instance reachesCol_def : ℒₒᵣ-relation₅[V] reachesCol := by
  unfold reachesCol
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ≤ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := ht); infer_instance
  apply DefinableRel₃.comp (P := level)
  · apply DefinableFunction₁.comp (F := worldOf); infer_instance
  · apply DefinableFunction₄.comp (F := run)
    · infer_instance
    · apply DefinableFunction₁.comp (F := graph)
      apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · infer_instance
    apply DefinableFunction₃.comp (F := GroundCode.entry) <;> infer_instance
  apply DefinableFunction₃.comp (F := GroundCode.entry) <;> infer_instance

def marksAt (o T S a : V) :=
  (member o (GroundCode.entry o T 0) a ∧ guarded o T a) ∧ π₁ a ≠ base (worldOf o) ∧
    ∀ i ≤ 5, level (worldOf o) (GroundCode.entry o S i) (GroundCode.entry o (Cell.spine a) i)

instance marksAt_def : ℒₒᵣ-relation₄[V] marksAt := by
  unfold marksAt
  apply Definable.and
  · apply Definable.and
    · apply DefinableRel₃.comp (P := member)
      · infer_instance
      · apply DefinableFunction₃.comp (F := GroundCode.entry) <;> infer_instance
      infer_instance
    apply DefinableRel₃.comp (P := guarded) <;> infer_instance
  apply Definable.and
  · apply Definable.not
    apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := base)
    apply DefinableFunction₁.comp (F := worldOf); infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
  apply DefinableRel₃.comp (P := level)
  · apply DefinableFunction₁.comp (F := worldOf); infer_instance
  · apply DefinableFunction₃.comp (F := GroundCode.entry) <;> infer_instance
  apply DefinableFunction₃.comp (F := GroundCode.entry)
  · infer_instance
  · apply DefinableFunction₁.comp (F := Cell.spine); infer_instance
  infer_instance

variable (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
variable (t : Valid false (graph (worldOf o)) (unit (worldOf o)) (carrier (worldOf o)))
variable (hb : (point t (start o) (ht o)).val = base (worldOf o)) (hi : 5+1 ≤ ht o)

theorem marksAt_iff (T S a : V) :
    marksAt o T S a ↔ Window.Marks (trial R ar t hb hi) T S a := by
  simp only [marksAt,member_iff t hb,guard_iff t hb (plain V),GroundCode.entry_eq t]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun i => imp_congr Iff.rfl ?_))
  exact (t.rep.tied (point t S i) (point t (Cell.spine a) i))

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
