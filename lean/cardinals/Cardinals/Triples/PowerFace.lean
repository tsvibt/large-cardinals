module

public import Cardinals.Triples.HistoryLevels
public import Cardinals.Triples.HistoryTransport
public import Cardinals.Triples.SavedLabel

/-!
# Reuse a qualified spine for a record with new parameters
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}
variable (A : Trial V)
/-- A spine supplied by an old positive label can be used at the
later column even when the new parameters have just been named. -/
theorem old_spine (av : Available A.t A.H A.h A.B T) (step : Edge A.t A.h T S)
    (ha : usable A T a) (pos : ¬leq A.w (π₁ a) (base A.w)) :
    Position A.t (Cell.spine a) S 5 (5+1) := by
  have ne : π₁ a ≠ base A.w := by
    intro eq
    apply pos
    rw [eq,← A.hb]
    exact (A.t.rep.le _ _).mpr (A.t.table.le_refl _)
  have sh := Cell.shape_of A.t 5 A.B A.H A.hb (plain V) A.h ha.1 ne
  have old := top_pass A ha.1 step
  have next := send_usable A av step ha
  have nonzero : π₁ (passLabel A T S a) ≠ base A.w := by
    intro eq
    exact pos (eq ▸ old.2)
  have hit : Cell.Eligible A.t 5 S (passLabel A T S a) := next.2.2
  have loc := hit.resolve_left nonzero
  let g := Action.unit A.t (point A.t A.B A.H)
  have le : A.t.table.le (g.fn (point A.t T 0)) (point A.t S 0) := by
    rw [Action.unit_apply]; exact A.t.table.le_of_lt (step.sep zero_le zero_le)
  have send : g.Sends 5 (Cell.spine a) (Cell.spine (passLabel A T S a)) :=
    Cell.Shape.push A.t 5 A.hb sh g le step.target.start
  apply Cell.transfer A.t 5 loc g
  · intro i hi
    have same := send i hi
    rw [Action.unit_apply] at same ⊢
    exact A.t.table.tie_symm same
  · intro i _
    rw [Action.unit_apply]; exact A.t.table.tie_refl _
  rw [Action.unit_apply]; exact A.t.table.le_refl _

theorem earlier_face (av : Available A.t A.H A.h A.B T) (step : Edge A.t A.h T S)
    (ha : usable A T a) (pos : ¬leq A.w (π₁ a) (base A.w))
    (B₀ : Labels (carrier A.w)) (large : A.t.table.lt (point A.t A.B A.H) B₀)
    (below : ¬leq A.w (boundary a) B₀) :
    A.t.table.lt B₀ (point A.t T 0) ∧
    ∃ p, ArithmeticRecord.Active A.t (coord A.t S 0) p ∧
      Position A.t (π₂ p) S 5 (5+1) ∧
      A.t.table.le (point A.t (π₂ p) 0) (point A.t T 0) ∧
      level A.w B₀ (π₁ p) ∧ level A.w (π₁ a) (atPos A.t p 5) := by
  have ne : π₁ a ≠ base A.w := by
    intro eq
    apply pos
    rw [eq,← A.hb]; exact (A.t.rep.le _ _).mpr (A.t.table.le_refl _)
  have sh := Cell.shape_of A.t 5 A.B A.H A.hb (plain V) A.h ha.1 ne
  let U := Cell.spine a
  have col : Column A.t 5 U := sh.2.1
  have early : A.t.table.lt B₀ (point A.t U 0) := by
    intro bad
    exact below ((A.t.2.2.2 _ ((raw A).ordered.coherent A.t ha.1).1
      _ (point A.t U 0).property _ B₀.property).2 sh.2.2.2.2.1 ((A.t.rep.le _ _).mpr bad))
  have atT : Cell.Eligible A.t 5 T a := ha.2.2
  obtain ⟨_,_,wit,_,send,_⟩ := atT.resolve_left ne
  have le (i : V) (hi : i ≤ 5) : A.t.table.le (point A.t U i) (point A.t T i) :=
    A.t.table.le_trans (extensive A.t wit _) (send i hi).1
  have top := (lt_add_one (5 : V)).le.trans A.high
  let X := point A.t S 0
  let q := ⟪B₀.val,MatrixPA.clip A.w 5 U⟫
  have good : ArithmeticRecord.ReadyAt A.t X q := by
    simp only [ArithmeticRecord.ReadyAt,ArithmeticRecord.Basic,q,pi₁_pair,pi₂_pair,atPos,coord]
    rw [point_clip col zero_le,point_clip col le_rfl,← A.hb]
    exact ⟨X.property,⟨B₀.property,clean_clip col⟩,
      fun h => large ((A.t.rep.le B₀ (point A.t A.B A.H)).mp h),
      fun h => early ((A.t.rep.le (point A.t U 0) B₀).mp h),
      fun h => step.sep top zero_le (A.t.table.le_trans
        ((A.t.rep.le X (point A.t U 5)).mp h) (le _ le_rfl))⟩
  let g := Action.unit A.t (point A.t A.B A.H)
  have live := live_of A.hb g (x := X) (y := X)
    (by rw [Action.unit_apply]; exact A.t.table.le_refl _) step.target.start
  obtain ⟨target,ok⟩ := good.push A.hb live
  let p := ArithmeticRecord.move A.t (code A.w 0 0) q
  have go : g.Sends 5 U (π₂ p) := by
    intro i hi
    have e := (at_action g (point A.t (π₂ q) i)
      (point A.t (π₂ p) i).property).mp (target.2.2 i hi)
    simpa only [q,pi₂_pair,point_clip col hi] using e
  have tie (i : V) (hi : i ≤ 5) : A.t.table.tie (point A.t U i) (point A.t (π₂ p) i) := by
    simpa only [g,Action.unit_apply] using go i hi
  have cut : level A.w (zget (code A.w g.length g.code) B₀) (π₁ p) := by
    have tmp := target.2.1
    simp only [q,pi₁_pair] at tmp
    exact tmp
  rw [eval_action g B₀,Action.unit_apply] at cut
  refine ⟨A.t.table.lt_of_lt_of_le early (le _ zero_le),p,⟨ok,fun e => step.target.start (Subtype.ext e)⟩,
    ?_,A.t.table.le_trans (tie _ zero_le).2 (le _ zero_le),cut,?_⟩
  · refine Cell.transfer A.t 5 (old_spine A av step ha pos) g go ?_ ?_
    · intro i _
      rw [Action.unit_apply]; exact A.t.table.tie_refl _
    rw [Action.unit_apply]; exact A.t.table.le_refl _
  let Y : Labels (carrier A.w) := ⟨_,top_mem A ha.1⟩
  exact (A.t.rep.tied Y (point A.t (π₂ p) 5)).mpr (A.t.table.tie_trans
    ((A.t.rep.tied Y (point A.t U 5)).mp sh.2.2.2.1) (tie _ le_rfl))

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
