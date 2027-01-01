module

public import Cardinals.Triples.SavedPredicate

/-!
# Close the query under tied first coordinates and a larger final bound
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
namespace SavedRecord
open Records OnePair ArithmeticRecord
variable {w B H h x y z u v a p q i j r s f g c b X Y S T U A O W Z m n k : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w}
namespace Job
variable (P : Job V)

abbrev Test := RankTest (P.F.prod P.D.K) P.r

def read (N : P.Test) (p T z : V) :=
  OnePair.Read P.R P.low N (P.cut p) (left p) (right p) (arg p) T z

theorem read_def (N : P.Test) : ℒₒᵣ-relation₃ (P.read N) := by
  have dr : ℒₒᵣ-relation₃ P.R.rel :=
    (Plan.inputs P.D.t 5 P.D.B P.D.H P.D.hb (plain V) P.D.h).pair_arith P.D.t P.D.hb
  have := varying_arith dr P.low N
  have d : ℒₒᵣ-relation₃[V] (fun p T z =>
      varying P.R P.low N ⟪coord P.D.t (spine p) 0,left p⟫ (right p) (arg p) T z) := by
    apply DefinableRel₅.comp (P := varying P.R P.low N)
    · apply DefinableFunction₂.comp (F := pair)
      · apply DefinableFunction₂.comp (F := coord P.D.t)
        · apply DefinableFunction₁.comp (F := spine); infer_instance
        infer_instance
      apply DefinableFunction₁.comp (F := left); infer_instance
    · apply DefinableFunction₁.comp (F := right); infer_instance
    · apply DefinableFunction₁.comp (F := arg); infer_instance
    all_goals infer_instance
  refine d.of_iff fun env => ?_
  simp only [read,read_iff_coded,coded,varying,pi₁_pair,pi₂_pair,cut,coord]

def mark (N : P.Test) (x p r s z : V) :=
  ∃ T, Column P.D.t (1+1) T ∧ level P.D.w (coord P.D.t T 0) x ∧
    level P.D.w (coord P.D.t T 1) r ∧ leq P.D.w (coord P.D.t T (1+1)) s ∧ P.read N p T z

theorem mark_def (N : P.Test) : ℒₒᵣ-relation₅ (P.mark N) := by
  have := P.read_def N
  unfold mark
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel.comp (P := Column P.D.t) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := level)
    · infer_instance
    · apply DefinableFunction₂.comp (F := coord P.D.t) <;> infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := level)
    · infer_instance
    · apply DefinableFunction₂.comp (F := coord P.D.t) <;> infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := leq)
    · infer_instance
    · apply DefinableFunction₂.comp (F := coord P.D.t) <;> infer_instance
    infer_instance
  apply DefinableRel₃.comp (P := P.read N) <;> infer_instance

def answers (x p r s z i : V) :=
  (i = 2 ∧ P.mark P.Y.neg x p r s z) ∨ (i = 3 ∧ P.mark P.Y.pos x p r s z)

end Job
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
