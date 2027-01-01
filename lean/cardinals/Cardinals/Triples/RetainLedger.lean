module

public import Cardinals.Triples.HistoryFresh

/-!
# Arithmetically coded lists of current records
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 3500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace Prior
open Records OnePair ArithmeticRecord SavedRecord Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax

variable {w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y : V}

namespace TrialOrder
variable (A : Trial V)

variable {P E : V}

/-- Qualification is retained even at a column without a long enough
future to read either sign. -/
def Kept (D b c n T q a : V) :=
  readyAt A D T n q ∧ usable A T a ∧ Durable A D b c n T q a

theorem kept_def (D b : V) : ℒₒᵣ-relation₅ (Kept A D b) := by
  have := ready_def A D
  have := usable_def A
  have := durable_def A D b
  unfold Kept
  apply Definable.and
  · apply DefinableRel₃.comp (P := readyAt A D) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := usable A) <;> infer_instance
  apply DefinableRel₅.comp (P := Durable A D b) <;> infer_instance

/-- P contains the formula codes and depths. E pairs each current
parameter tuple with the corresponding current label. -/
def Ledger (D b P m T E : V) :=
  ∀ i < m, Kept A D b (formulaOf P i) (depthOf P i) T (tupleOf E i) (labelOf E i)

theorem ledger_def (D b P : V) : ℒₒᵣ-relation₃ (Ledger A D b P) := by
  have := kept_def A D b
  have := formulaOf_def P
  have := depthOf_def P
  have := tupleOf_def (V := V)
  have := labelOf_def (V := V)
  unfold Ledger
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply DefinableRel₅.comp (P := Kept A D b)
  · apply DefinableFunction₁.comp (F := formulaOf P); infer_instance
  · apply DefinableFunction₁.comp (F := depthOf P); infer_instance
  · infer_instance
  · apply DefinableFunction₂.comp (F := tupleOf) <;> infer_instance
  apply DefinableFunction₂.comp (F := labelOf) <;> infer_instance

theorem ledger_read (old : Ledger A D b P m T E) (hi : i < m)
    (path : Chain A.t A.h (cost A.h+1) T U) (tail : Chain A.t A.h (cost A.h+1) U W) :
    RecordsBits A b (formulaOf P i) (depthOf P i) T U (tupleOf E i) (labelOf E i) := by
  have h := old i hi
  exact record_read A h.2.2 h.1.1 h.2.1.1 path.source _ _ path tail

theorem kept_land (saved : Kept A D b c n T q a)
    (src : Column A.t A.h T) (dst : Column A.t A.h U) (g : Word A)
    (go : Landing g A.h T U) :
    Kept A D b c n U
      ((par A D n).push g (point A.t T 0) (point A.t U 0) q)
      (A.L.push g (point A.t T 0) (point A.t U 0) a) := by
  have le := go.bound zero_le
  exact ⟨⟨(par A D n).push_valid g saved.1.1 le dst.start,
      go.carry ((qual A D n).raise A.high) src dst saved.1.1 saved.1.2⟩,
    ⟨A.L.push_valid g saved.2.1.1 le dst.start,
      go.carry (A.E.raise A.high) src dst saved.2.1.1 saved.2.1.2⟩,
    carry_record A saved.2.2 saved.1.1 saved.2.1.1 dst g go⟩

theorem kept_step (saved : Kept A D b c n T q a)
    (av : Available A.t A.H A.h A.B T) (step : Edge A.t A.h T U) :
    Kept A D b c n U (moveOld A D T U n q) (passLabel A T U a) :=
  ⟨⟨(par A D n).extend_valid saved.1.1
      (A.t.table.le_of_lt (step.sep zero_le zero_le)) step.target.start,
    (qual A D n).pass step A.high av.start saved.1.1 saved.1.2⟩,
    send_usable A av step saved.2.1,
    record_pass A saved.2.2 saved.1.1 saved.2.1.1 av step⟩

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
