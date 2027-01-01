module

public import Cardinals.Triples.HistoryCode

/-!
# Arithmetic finite choice of whole record arrays at varying columns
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

def allowedCode (N c n : V) := c+(n+1+1) ≤ N ∧ IsSemiformula ℒₛₑₜ (n+1+1) c

theorem allowedCode_def (N : V) : ℒₒᵣ-relation (allowedCode N) := by
  have := sf_def (M := V) ℒₛₑₜ
  unfold allowedCode
  apply Definable.and
  · apply DefinableRel.comp (P := (· ≤ ·))
    · apply DefinableFunction₂.comp (F := (· + ·))
      · infer_instance
      apply DefinableFunction₂.comp (F := (· + ·))
      · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
      infer_instance
    infer_instance
  apply DefinableRel.comp (P := IsSemiformula ℒₛₑₜ)
  · apply DefinableFunction₂.comp (F := (· + ·))
    · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    infer_instance
  infer_instance

def covers (N D b U T r : V) :=
  ∀ c n, allowedCode N c n → ∀ q, readyAt A D U n q →
    Stable A b c n T (moveOld A D U T n q) (zget r ⟪c,n,q⟫)

theorem covers_def (N D b : V) : ℒₒᵣ-relation₃ (covers A N D b) := by
  have := allowedCode_def N
  have := ready_def A D
  have := stable_all A b
  have := moveOld_def A D
  unfold covers
  iterate 2 apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := allowedCode N) <;> infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₃.comp (P := readyAt A D) <;> infer_instance
  apply DefinableRel₅.comp (P := Stable A b)
  · infer_instance
  · infer_instance
  · infer_instance
  · apply DefinableFunction₄.comp (F := moveOld A D) <;> infer_instance
  apply DefinableFunction₂.comp (F := zget)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair) <;> infer_instance

theorem covers_iff :
    covers A N D b U T r ↔ Catalog A N D b U T r :=
  ⟨fun f c n hc sf q hq held => f c n ⟨hc,sf⟩ q ⟨hq,held⟩,
    fun f c n h q hq => f c n h.1 h.2 q hq.1 hq.2⟩

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
