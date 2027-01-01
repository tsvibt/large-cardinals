module

public import Cardinals.Triples.HistoryCatalog

/-!
# Arithmetic positions of the parameter, installation and reading columns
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

def tick (h i : V) := (1+1+frontSize h+(cost h+1))*i
def site (h i : V) := tick h i + (1+1+frontSize h)
def span (h m l : V) := tick h m + (cost h+1+l)

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem tick_def (h : V) : ℒₒᵣ-function₁ (tick h) := by
  unfold tick
  apply DefinableFunction₂.comp (F := (· * ·)) <;> infer_instance

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem site_def (h : V) : ℒₒᵣ-function₁ (site h) := by
  have := tick_def h
  unfold site
  apply DefinableFunction₂.comp (F := (· + ·))
  · apply DefinableFunction₁.comp (F := tick h); infer_instance
  infer_instance

theorem tick_zero (h : V) : tick h 0 = 0 := by unfold tick; rw [mul_zero]

theorem tick_next (h i : V) : tick h (i+1) = site h i + (cost h+1) := by
  unfold site tick
  rw [mul_add,mul_one,add_assoc (_ * i) (1+1+frontSize h) (cost h+1)]

theorem tick_mono (h : V) (le : i ≤ j) : tick h i ≤ tick h j :=
  mul_le_mul_of_nonneg_left le zero_le

theorem before_site (h i : V) : tick h i < site h i := by
  have e : site h i = tick h i+1+1+frontSize h := by
    unfold site
    rw [← add_assoc,← add_assoc]
  rw [e]
  exact (lt_add_one _).trans_le (le_self_add.trans le_self_add)

theorem after_site (h i : V) : site h i < tick h (i+1) := by
  rw [tick_next,← add_assoc]
  exact le_self_add.trans_lt (lt_add_one _)

theorem earlier (h : V) (lt : i < j) : site h i < tick h j :=
  (after_site h i).trans_le (tick_mono h (lt_iff_succ_le.mp lt))

theorem inside (h l : V) (le : i ≤ m) : tick h i ≤ span h m l :=
  (tick_mono h le).trans le_self_add

def pastAt (h x i : V) := zget x (tick h i)
def putAt (h x i : V) := zget x (site h i)

theorem past_def (h x : V) : ℒₒᵣ-function₁ (pastAt h x) := by
  have := tick_def h
  unfold pastAt
  apply DefinableFunction₂.comp (F := zget)
  · infer_instance
  apply DefinableFunction₁.comp (F := tick h); infer_instance

theorem put_def (h x : V) : ℒₒᵣ-function₁ (putAt h x) := by
  have := site_def h
  unfold putAt
  apply DefinableFunction₂.comp (F := zget)
  · infer_instance
  apply DefinableFunction₁.comp (F := site h); infer_instance

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
