module

public import Cardinals.Triples.RetainAppend

/-!
# Why an additional record can be queried on every earlier output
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

variable {P E G s nums outs : V}

/-- The current column begins strictly after the tops of the retained labels. -/
def TopsBelow (m T E : V) :=
  ∀ i < m, ¬leq A.w (coord A.t T 0) (π₁ (labelOf E i))

theorem earlier_def : ℒₒᵣ-relation₃ (TopsBelow A) := by
  have := labelOf_def (V := V)
  unfold TopsBelow
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply Definable.not
  apply DefinableRel₃.comp (P := leq)
  · infer_instance
  · apply DefinableFunction₂.comp (F := coord A.t) <;> infer_instance
  apply DefinableFunction₁.comp (F := pi₁)
  apply DefinableFunction₂.comp (F := labelOf) <;> infer_instance

theorem earlier_final (seqData : Serial A N s m l D b T x r d)
    (req : RequestsAt N s m D P) (run : Executed A D T x r d P m E)
    (arr : FinalNames A s m T x d E nums outs)
    (out : ∀ i < m, labelOf G i = zget outs i) :
    TopsBelow A m (pastAt A.h x m) G := by
  intro i hi
  rw [out i hi,arr.2 i hi]
  obtain ⟨ok,same⟩ := output_level A seqData req run hi le_rfl
  have edge : Edge A.t A.h (pastAt A.h x i) (pastAt A.h x m) :=
    seqData.path.2 _ _ ((before_site A.h i).trans (earlier A.h hi))
      (inside A.h l le_rfl)
  let X := point A.t (pastAt A.h x i) 5
  let Y := point A.t (pastAt A.h x m) 0
  intro bad
  exact edge.sep ((lt_add_one (5 : V)).le.trans A.high) zero_le
    ((A.t.rep.le Y X).mp ((A.t.2.2.2 _ Y.property _ (top_mem A ok.1) _ X.property).2 bad same.2))

theorem earlier_move (old : Ledger A D b P m T E) (lo : TopsBelow A m T E)
    {g : Word A} (carried : Carries A D P m T E U G g)
    (le : A.t.table.le (g.fn (point A.t T 0)) (point A.t U 0))
    (dst : Column A.t A.h U) : TopsBelow A m U G := by
  intro i hi
  rw [(carried i hi).2]
  have ha := (old i hi).2.1.1
  have next := A.L.push_valid g ha le dst.start
  let I : Labels (carrier A.w) := ⟨π₁ (labelOf E i),top_mem A ha⟩
  let X := point A.t T 0
  let Y := point A.t U 0
  have lt : A.t.table.lt I X := fun cmpXY => lo i hi ((A.t.rep.le X I).mpr cmpXY)
  have below := A.t.table.lt_of_lt_of_le
    (g.map.strict lt (A.t.table.tie_ne_of_le le dst.start)) le
  have live := live_of A.hb g le dst.start
  have eq : level A.w (π₁ (A.L.push g X Y (labelOf E i))) (zget (code A.w g.length g.code) I) :=
    ((raw A).ordered.signed.stable A.t ha _ _ live).1
  rw [eval_action g I] at eq
  intro bad
  exact below ((A.t.rep.le Y (g.fn I)).mp
    ((A.t.2.2.2 _ Y.property _ (top_mem A next) _ (g.fn I).property).2 bad eq.1))

theorem covered (cut : level A.w (coord A.t T 0) (boundary a))
    (ha : A.L.valid (point A.t U 0) a) (hu : A.L.valid (point A.t T 0) u)
    (lo : ¬leq A.w (coord A.t T 0) (π₁ u)) (step : Edge A.t A.h T U) :
    ¬leq A.w (boundary a) (π₁ (passLabel A T U u)) := by
  have h := A.L.extend_valid hu (A.t.table.le_of_lt (step.sep zero_le zero_le)) step.target.start
  have mem := ((raw A).ordered.coherent A.t ha).1
  intro bad
  exact lo ((A.t.2.2.2 _ (point A.t T 0).property _ mem _ (top_mem A hu)).2 cut.1
    ((A.t.2.2.2 _ mem _ (top_mem A h) _ (top_mem A hu)).2 bad (top_pass A hu step).1))

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
