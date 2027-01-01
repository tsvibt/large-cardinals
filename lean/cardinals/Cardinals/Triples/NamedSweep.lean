module

public import Cardinals.Triples.NamedLocal

/-!
# Internal induction over requests within one trial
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
namespace Named

variable {s P E G J I L M : V} {A : Trial V}

namespace Tokens
variable {R : V → V → Prop} {C : Condition V m s} {F₀ : Page V}

/-- All quantifiers here range over the arithmetic model. In particular
the trial and compiler are parameters outside the induction. -/
def progress (A : Trial V) (N : V) (C : Condition V m s) (D b P B i : V) :=
  ∃ T E I Y, Available A.t A.H A.h A.B T ∧ Ledger A D b P m T E ∧
    TopsBelow A m T E ∧ Names A s T I ∧ C.holds A D b ⟨T,P,E,I⟩ ∧
    complete N s i (frame D b T I) ∧ Chain A.t A.h (blocks A.h (zget B i)) T Y

theorem progress_def (A : Trial V) (N : V) (test : Local C) (D b P B : V) :
    ℒₒᵣ-predicate (progress A N C D b P B) := by
  have := ledger_def A D b P
  have := earlier_def A
  have := names_def A s
  have := test A D b P
  have := complete_def N s
  have := blocks_def (V := V)
  have fr : ℒₒᵣ-function₄[V] frame := by
    unfold frame
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  unfold progress
  iterate 4 apply Definable.exs
  apply Definable.and
  · apply DefinableRel₄.comp (P := Available A.t) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := Ledger A D b P) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := TopsBelow A) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Names A s) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := fun T E I => C.holds A D b ⟨T,P,E,I⟩) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := complete N s)
    · infer_instance
    apply DefinableFunction₄.comp (F := frame) <;> infer_instance
  apply DefinableRel₄.comp (P := Chain A.t)
  · infer_instance
  · apply DefinableFunction₂.comp (F := blocks)
    · infer_instance
    apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  · infer_instance
  infer_instance

theorem sweep (test : Local C) (budget : Reserves k u B)
    (run : Realizes R N C A D b F₀)
    (path : Chain A.t A.h (blocks A.h (zget B 0)) F₀.col W) :
    ∃ (F₁ : Page V) (Y : V), Realizes R N (C.both (settled N m s u)) A D b F₁ ∧
      Chain A.t A.h (blocks A.h k) F₁.col Y := by
  have all : ∀ i ≤ u, progress A N C D b F₀.codes B i := by
    refine Descent.induction ?_ ?_ ?_
    · have := progress_def A N test D b F₀.codes B
      apply Definable.imp
      · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
      apply DefinablePred.comp (P := progress A N C D b F₀.codes B); infer_instance
    · exact fun _ => ⟨_,_,_,_,run.av,run.ledger,run.below,run.names,run.seen,
        by simp [complete],path⟩
    intro i ih hi
    have small := lt_iff_succ_le.mpr hi
    obtain ⟨T,E,I,Y,av,old,below,names,seen,hit,room⟩ := ih small.le
    have prev : Realizes R N C A D b ⟨T,F₀.codes,E,I⟩ :=
      ⟨run.rel,run.baseCol,run.bank,av,old,below,names,seen⟩
    rw [budget.2 i small] at room
    obtain ⟨⟨U,P,G,J⟩,Z,eq,next,doneAt,tail⟩ := settle_next prev hit room
    change P = F₀.codes at eq
    subst P
    exact ⟨U,G,J,Z,next.av,next.ledger,next.below,next.names,next.seen,doneAt,tail⟩
  obtain ⟨T,E,I,Y,av,old,below,names,seen,hit,room⟩ := all u le_rfl
  have last : Realizes R N C A D b ⟨T,F₀.codes,E,I⟩ :=
    ⟨run.rel,run.baseCol,run.bank,av,old,below,names,seen⟩
  rw [budget.1] at room
  exact ⟨⟨T,F₀.codes,E,I⟩,Y,⟨run.rel,run.baseCol,run.bank,av,old,below,names,
    seen,(settled_iff last u).mpr hit⟩,room⟩

/-- The bound need not be externally standard. This keeps any locally
arithmetic base condition, without an arithmetic test across trials. -/
theorem batch (test : Local C) (op : Open R N C) (u : V) :
    Open R N (C.both (settled N m s u)) := by
  intro h k
  obtain ⟨B,budget⟩ := reserves k u
  obtain ⟨M,D,b,F₀,W,run,high,path⟩ := op h (zget B 0)
  obtain ⟨F₁,Y,last,tail⟩ := sweep test budget run path
  exact ⟨M,D,b,F₁,Y,last,high,tail⟩


end Tokens
end Named
end TrialOrder
end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
