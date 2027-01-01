module

public import Cardinals.Triples.HistoryRange

/-!
# Simultaneous arithmetic choice with strict range constraints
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

theorem choose_one (win : Window A N D b x i) :
    ∃ r, covers A N D b (pastAt A.h x i) (putAt A.h x i) r ∧ fenced A N D b x i r := by
  let U := pastAt A.h x i
  let T := putAt A.h x i
  have ld : Bounded A.L := bounded_labels (Ground.pool A.t A.H A.B
    (Cell.policy A.t 5 A.B A.H A.hb (plain V) A.h)) A.t A.hb
  obtain ⟨B,cap⟩ := bound_all ld (width D N)
  have := entry_def A D b U T
  have := marked_def A x
  have := mobile_def A D b U T
  have ar : ℒₒᵣ-relation[V] (fun k a => entry A D b U T k a ∧ marked A x i a ∧ mobile A D b U T k a) := by
    apply Definable.and
    · apply DefinableRel.comp (P := entry A D b U T) <;> infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := marked A x) <;> infer_instance
    apply DefinableRel.comp (P := mobile A D b U T) <;> infer_instance
  obtain ⟨r,hr⟩ := tabulate_partial ar (⟪N,N,B⟫+1)
  obtain ⟨trial,X,old,loc⟩ := win
  obtain ⟨Z,tail⟩ := trial.2.2.2.2.2.2.1
  have chosen (c n : V) (ok : allowedCode N c n) (q : V) (hq : readyAt A D U n q) :
      entry A D b U T ⟪c,n,q⟫ (zget r ⟪c,n,q⟫) ∧ marked A x i (zget r ⟪c,n,q⟫) ∧
        mobile A D b U T ⟪c,n,q⟫ (zget r ⟪c,n,q⟫) := by
    have cn : c ≤ N := le_self_add.trans ok.1
    have nn : n ≤ N := by
      have lt : n ≤ n+1+1 := le_self_add.trans le_self_add
      exact lt.trans (le_add_self.trans ok.1)
    have wide : width D n ≤ width D N := by
      unfold width
      rw [add_comm (D+1),add_comm (D+1)]
      exact add_le_add_left nn _
    have capq := cap _ wide _ (point A.t U 0).property q hq.1
    have small := (pair_le_pair cn (pair_le_pair nn capq)).trans_lt (lt_add_one _)
    obtain ⟨a,stable,cut,topTie,src⟩ := loc c n ok.1 ok.2 q hq.1 hq.2
    have valid := (stable _ Z trial.2.2.2.2.2.1 tail).1
    have step := trial.2.2.2.2.1
    have good := (par A D n).extend_valid hq.1 (A.t.table.le_of_lt (step.sep zero_le zero_le))
      step.target.start
    exact hr _ small ⟨a,(entry_iff A D b U T c n q a).mpr stable,
      mark_of_cut A old valid cut topTie,
      (mobile_iff A D b U T c n q a).mpr (durable A trial.2.2.1 good src)⟩
  exact ⟨r,fun c n ok q hq => (entry_iff A D b U T c n q _).mp (chosen c n ok q hq).1,
    fun c n ok q hq => ⟨(chosen c n ok q hq).2.1,
      (mobile_iff A D b U T c n q _).mp (chosen c n ok q hq).2.2⟩⟩

theorem several (all : ∀ i < m, Window A N D b x i) :
    ∃ table, ∀ i < m,
      Catalog A N D b (pastAt A.h x i) (putAt A.h x i) (zget table i) ∧
      fenced A N D b x i (zget table i) := by
  have := covers_def A N D b
  have := fenced_def A N D b x
  have := past_def A.h x
  have := put_def A.h x
  have ar : ℒₒᵣ-relation[V] (fun i r =>
      covers A N D b (pastAt A.h x i) (putAt A.h x i) r ∧ fenced A N D b x i r) := by
    apply Definable.and
    · apply DefinableRel₃.comp (P := covers A N D b)
      · apply DefinableFunction₁.comp (F := pastAt A.h x); infer_instance
      · apply DefinableFunction₁.comp (F := putAt A.h x); infer_instance
      infer_instance
    apply DefinableRel.comp (P := fenced A N D b x) <;> infer_instance
  obtain ⟨R,hr⟩ := array_choice (n := m) ar (fun i hi => choose_one A (all i hi))
  exact ⟨R,fun i hi => ⟨(covers_iff A).mp (hr i hi).1,(hr i hi).2⟩⟩

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
