module

public import Cardinals.Triples.HistoryFill

/-!
# Executing a dependent request list by internal induction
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

variable {s C J I P Q E G R L Y' : V}

theorem add_entry (seqData : Serial A N s m l D b T x r d)
    (req : RequestsAt N s m D P) (hi : i < m) (old : Executed A D T x r d P i E) :
    ∃ G, Executed A D T x r d P (i+1) G ∧ ∀ j < i, zget G j = zget E j := by
  obtain ⟨q,good,filled⟩ := realize_next A seqData req hi old
  obtain ⟨a,ha⟩ := constant_array ⟪q,issued P r i q⟫ 1
  obtain ⟨G,keep,last⟩ := append_letters E i a 1
  have atI := (last 0 _root_.zero_lt_one).trans (ha 0 _root_.zero_lt_one)
  rw [add_zero] at atI
  refine ⟨G,?_,keep⟩
  intro j hj
  rcases (lt_succ_iff_le.mp hj).lt_or_eq with lt | rfl
  · have prev := old j lt
    have same : tupleOf G j = tupleOf E j := by unfold tupleOf; rw [keep j lt]
    have eq : labelOf G j = labelOf E j := by unfold labelOf; rw [keep j lt]
    unfold doneAt
    rw [same,eq]
    refine ⟨prev.1,prev.2.1,?_⟩
    intro k hk
    exact resolve_old A ((req j (lt.trans hi)).2 k hk)
      (fun v hv => keep v (hv.trans lt)) (prev.2.2 k hk)
  · unfold doneAt tupleOf labelOf
    rw [atI,pi₁_pair,pi₂_pair]
    refine ⟨good,rfl,?_⟩
    intro k hk
    exact resolve_old A ((req _ hi).2 k hk) keep (filled k hk)

theorem execute (seqData : Serial A N s m l D b T x r d)
    (req : RequestsAt N s m D P) : ∃ E, Executed A D T x r d P m E := by
  suffices ∀ k ≤ m, ∃ E, Executed A D T x r d P k E from this m le_rfl
  refine Descent.induction ?_ ?_ ?_
  · have := executed_def A D T x r d P
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    apply Definable.exs
    apply DefinableRel.comp (P := Executed A D T x r d P) <;> infer_instance
  · exact fun _ => ⟨0,by simp [Executed]⟩
  intro k ih hk
  have small := lt_iff_succ_le.mpr hk
  obtain ⟨E,old⟩ := ih small.le
  obtain ⟨G,ok,_⟩ := add_entry A seqData req small old
  exact ⟨G,ok⟩

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
