module

public import Cardinals.Triples.SavedCurrent

/-!
# The saved past as a rank test, stable under simultaneous images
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

def aligned (p : V) :=
  ∀ i ≤ 5, level P.D.w (coord P.D.t (spine p) i) (coord P.D.t (left p) i)

theorem aligned_def : ℒₒᵣ-predicate P.aligned := by
  unfold aligned
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
  apply DefinableRel₃.comp (P := level)
  · infer_instance
  · apply DefinableFunction₂.comp (F := coord P.D.t)
    · apply DefinableFunction₁.comp (F := spine); infer_instance
    infer_instance
  apply DefinableFunction₂.comp (F := coord P.D.t)
  · apply DefinableFunction₁.comp (F := left); infer_instance
  infer_instance

theorem aligned_at (al : P.aligned p) (i : V) (hi : i ≤ 5) :
    P.D.t.table.tie (point P.D.t (spine p) i) (point P.D.t (left p) i) :=
  (P.D.t.rep.tied (point P.D.t (spine p) i) (point P.D.t (left p) i)).mp (al i hi)

theorem aligned_image (al : P.aligned p) {j : P.Act} (moved : P.Images j p q) : P.aligned q := by
  intro i hi
  have high := (lt_add_one (5 : V)).le.trans P.D.high
  exact (P.D.t.rep.tied (point P.D.t (spine q) i) (point P.D.t (left q) i)).mpr
    (P.D.t.table.tie_trans (P.D.t.table.tie_symm (moved.cell i hi))
      (P.D.t.table.tie_trans (j.map.tie (P.aligned_at al i hi)) (moved.first i (hi.trans high))))

/-- The face can belong to an earlier cell than the saved parameters.
The request only needs fixation below the face and eligibility at T. -/
def situated (T p : V) :=
  leq P.D.w (coord P.D.t (spine p) 0) (coord P.D.t (left p) 0) ∧
    Position P.D.t (spine p) T 5 (5+1)

theorem situated_def : ℒₒᵣ-relation P.situated := by
  unfold situated
  apply Definable.and
  · apply DefinableRel₃.comp (P := leq)
    · infer_instance
    · apply DefinableFunction₂.comp (F := coord P.D.t)
      · apply DefinableFunction₁.comp (F := spine); infer_instance
      infer_instance
    apply DefinableFunction₂.comp (F := coord P.D.t)
    · apply DefinableFunction₁.comp (F := left); infer_instance
    infer_instance
  apply DefinableRel₄.comp (P := Position P.D.t)
  · apply DefinableFunction₁.comp (F := spine); infer_instance
  · infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance

theorem situated_of_aligned (al : P.aligned p) (edge : Edge P.D.t P.D.h (left p) T) :
    P.situated T p := by
  obtain ⟨n,v,w,fix,send,cap⟩ := edge.at_pos (lt_add_one 5) P.D.high
  refine ⟨(al 0 zero_le).1,n,v,w,fix.mono (P.aligned_at al 0 zero_le).1,?_,cap⟩
  exact fun i hi => P.D.t.table.tie_trans ((act_end P.D.t w).tie
    (P.aligned_at al i hi)) (send i hi)

theorem situated_image (loc : P.situated T p) {j : P.Act} (moved : P.Images j p q)
    (go : j.Sends P.D.h T U) : P.situated U q := by
  have old := (P.D.t.rep.le (P.cut p) (P.atLeft p)).mp loc.1
  have low := P.D.t.table.le_trans (moved.cell 0 zero_le).2
    (P.D.t.table.le_trans (j.map.le old) (moved.first 0 zero_le).1)
  exact ⟨(P.D.t.rep.le _ _).mpr low,Cell.transfer P.D.t 5 loc.2 j moved.cell
    (go.mono ((lt_add_one _).le.trans P.D.high)) (go _ P.D.high).1⟩

theorem situated_grow (loc : P.situated T p) (up : Raised P.D.t P.D.h T U) :
    P.situated U p := by
  refine ⟨loc.1,Cell.transfer P.D.t 5 loc.2 (Action.unit P.D.t (point P.D.t P.D.B P.D.H)) ?_ ?_ ?_⟩
  · intro i _
    rw [Action.unit_apply]
    exact P.D.t.table.tie_refl _
  · intro i hi
    rw [Action.unit_apply]
    exact up.earlier _ (hi.trans_lt ((lt_add_one _).trans_le P.D.high))
  rw [Action.unit_apply]
  exact up.mono P.D.high

def past (start : Column P.D.t P.D.H P.D.B) (params : RankTest P.F P.r) :
    RankTest P.plan.dom P.D.h where
  holds T p := Available P.D.t P.D.H P.D.h P.D.B (left p) ∧ Edge P.D.t P.D.h (right p) T ∧
    P.situated T p ∧ params.holds (left p) (arg p)
  defined := by
    have := params.defined
    have := P.situated_def
    apply Definable.and
    · apply DefinableRel₄.comp (P := Available P.D.t)
      · infer_instance
      · infer_instance
      · infer_instance
      apply DefinableFunction₁.comp (F := left); infer_instance
    apply Definable.and
    · apply DefinableRel₃.comp (P := Edge P.D.t)
      · infer_instance
      · apply DefinableFunction₁.comp (F := right); infer_instance
      infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := P.situated) <;> infer_instance
    apply DefinableRel.comp (P := params.holds)
    · apply DefinableFunction₁.comp (F := left); infer_instance
    apply DefinableFunction₁.comp (F := arg); infer_instance
  image := by
    intro T U p _ dst ok j go old
    change P.valid _ p at ok
    obtain ⟨next,moved⟩ := P.step ok j (live_of P.D.hb j (go 0 zero_le).1 dst.start)
    have front := next.2.2.2.1
    refine ⟨send_avail old.1 start front.source moved.first,
      send_edge old.2.1 front.target dst moved.last go,P.situated_image old.2.2.1 moved go,?_⟩
    have hit := params.image (ok.2.2.2.1.source.truncate P.rh.le)
      (front.source.truncate P.rh.le) ok.2.2.2.2 j (moved.first.mono P.rh.le) old.2.2.2
    rw [← moved.param] at hit
    exact hit
  grow := by
    intro T U p _ dst ok up old
    have same : P.plan.dom.extend (point P.D.t T 0) (point P.D.t U 0) p = p := P.unit_shift ok
    rw [same]
    exact ⟨old.1,raise_edge old.2.1 dst up (zero_le.trans_lt P.rh),
      P.situated_grow old.2.2.1 up,old.2.2.2⟩

end Job
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
