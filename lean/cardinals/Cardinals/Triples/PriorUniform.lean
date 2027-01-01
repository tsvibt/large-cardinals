module

public import Cardinals.Triples.PriorIndex

/-!
# Simultaneous internal record and numerical arrays on a common trial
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

def Catalog (N D b U T r : V) :=
  ∀ c n, c+(n+1+1) ≤ N → IsSemiformula ℒₛₑₜ (n+1+1) c →
    ∀ q, (par A D n).valid (point A.t U 0) q → (qual A D n).holds U q →
      Stable A b c n T ((par A D n).extend (point A.t U 0) (point A.t T 0) q)
        (zget r ⟪c,n,q⟫)

theorem catalog (all : OnTrial A N D b U T W) : ∃ r, Catalog A N D b U T r := by
  have ld : Bounded A.L := bounded_labels (Ground.pool A.t A.H A.B
    (Cell.policy A.t 5 A.B A.H A.hb (plain V) A.h)) A.t A.hb
  obtain ⟨B,cap⟩ := bound_all ld (width D N)
  obtain ⟨r,hr⟩ := tabulate_partial (entry_def A D b U T) (⟪N,N,B⟫+1)
  refine ⟨r,?_⟩
  intro c n small sf q hq held
  have cn : c ≤ N := le_self_add.trans small
  have nn : n ≤ N := by
    have lt : n ≤ n+1+1 := le_self_add.trans le_self_add
    exact lt.trans (le_add_self.trans small)
  have wide : width D n ≤ width D N := by
    unfold width
    rw [add_comm (D+1),add_comm (D+1)]
    exact add_le_add_left nn _
  have capq := cap _ wide _ (point A.t U 0).property q hq
  have hi := (pair_le_pair cn (pair_le_pair nn capq)).trans_lt (lt_add_one _)
  obtain ⟨a,ha⟩ := all.2.2.2.2.2.2.2 c n small sf q hq held
  exact (entry_iff A D b U T c n q _).mp
    (hr _ hi ⟨a,(entry_iff A D b U T c n q a).mpr ha⟩)

theorem numbers_def (T : V) : ℒₒᵣ-relation (A.Number T) := by
  have dl := A.L.defined
  have de := A.E.defined
  unfold Trial.Number
  apply Definable.and
  · apply DefinableRel.comp (P := A.L.valid) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := A.E.holds) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₂.comp (F := LabelsPA.fieldAt) <;> infer_instance
  infer_instance

/-- The arrays are elements of the PA model, even for nonstandard cutoffs.
The record address contains the original tuple, before passage to T. -/
theorem uniform_in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N s : V) :
    ∃ (A : Trial V) (D b U T W r d : V), A.rel = R ∧ Supported A N s D b U T W ∧
      Catalog A N D b U T r ∧ ∀ k ≤ s, A.Number T k (zget d k) := by
  obtain ⟨M,D,b,U,T,W,eq,ok⟩ := in_model model R ar N s
  obtain ⟨r,hr⟩ := catalog M ok.1
  obtain ⟨d,hd⟩ := array_choice (n := s+1) (numbers_def M T)
    (fun i hi => ok.2.1 _ (lt_succ_iff_le.mp hi))
  exact ⟨M,D,b,U,T,W,r,d,eq,ok,hr,fun k hk => hd k (lt_succ_iff_le.mpr hk)⟩

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
