module

public import Cardinals.Triples.CapProgram
public import Cardinals.Triples.HistoryLevels

/-!
# A qualified label whose first spine coordinate is the designated cutoff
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

namespace Window
variable {s C J I P Q E G R L O : V}

variable (M : Trial V)

theorem seed_ties (b : Labels (carrier M.w))
    (large : M.t.table.lt (point M.t M.B M.H) b)
    (below : M.t.table.lt b (point M.t Q 0)) (edge : Edge M.t M.h Q S) :
    ∀ i ≤ 5, M.t.table.tie (point M.t Q i) (point M.t (π₂ (M.seed b Q)) i) := by
  have high := (lt_add_one (5 : V)).le.trans M.high
  let x := point M.t S 0
  let p := ⟪b.val,clip M.w 5 Q⟫
  have raw : ReadyAt M.t x p := by
    simp only [ReadyAt,Basic,p,pi₁_pair,pi₂_pair,atPos,coord]
    rw [point_clip (r := 5) (edge.source.truncate high) zero_le,
        point_clip (r := 5) (edge.source.truncate high) le_rfl,← M.hb]
    exact ⟨x.property,⟨b.property,clean_clip (edge.source.truncate high)⟩,
      fun h => large ((M.t.rep.le b (point M.t M.B M.H)).mp h),fun h => below ((M.t.rep.le (point M.t Q 0) b).mp h),
      fun h => edge.sep high zero_le ((M.t.rep.le x (point M.t Q 5)).mp h)⟩
  let j := Action.unit M.t (point M.t M.B M.H)
  have live := live_of M.hb j (x := x) (y := x)
    (by rw [show j.fn x = x from Action.unit_apply _ _ _]; exact M.t.table.le_refl x)
    edge.target.start
  obtain ⟨target,_⟩ := raw.push M.hb live
  have eq (i : V) (hi : i ≤ 5) :
      M.t.table.tie (point M.t Q i) (point M.t (π₂ (M.seed b Q)) i) := by
    have e := (at_action j (point M.t (π₂ p) i)
      (point M.t (π₂ (M.seed b Q)) i).property).mp (target.2.2 i hi)
    simpa only [j,p,Action.unit_apply,pi₂_pair,point_clip (edge.source.truncate high) hi] using e

  exact eq

def Marks (T S a : V) :=
  usable M T a ∧ π₁ a ≠ base M.w ∧
    ∀ i ≤ 5, M.t.table.tie (point M.t S i) (point M.t (Cell.spine a) i)

theorem mark_index (ok : Active M.t (coord M.t T 0) p)
    (e : M.E.holds T (M.index (coord M.t T 0) p))
    (tie : ∀ i ≤ 5, M.t.table.tie (point M.t S i) (point M.t (π₂ p) i)) :
    Marks M T S (M.index (coord M.t T 0) p) := by
  obtain ⟨valid,rep,above⟩ := M.admit ok
  have sp : Cell.spine (M.index (coord M.t T 0) p) = π₂ p :=
    (M.plan.spine (M.plan.here rep)).trans (M.plan.prefix_eq M.fields ok)
  refine ⟨⟨valid,e⟩,fun bad => above ?_,?_⟩
  · rw [bad,← M.hb]
    exact (M.t.rep.le _ _).mpr (M.t.table.le_refl _)
  rwa [sp]

theorem mark_iff (m : Marks M T S a) (hu : M.L.valid (point M.t T 0) u) :
    mixed M ⟪u,a⟫ ↔ M.t.table.lt (topOf M hu) (point M.t S 0) := by
  have notNum : ¬M.truth ⟪u,a⟫ := fun yes => m.2.1 (by simpa only [pi₂_pair] using yes.2.1)
  rw [mixed,or_iff_right notNum,pi₁_pair,pi₂_pair,inside_iff M hu m.1.1,and_iff_right m.2.1]
  have eq := m.2.2 0 zero_le
  exact ⟨fun h => M.t.table.lt_of_lt_of_le h eq.2,fun h => M.t.table.lt_of_lt_of_le h eq.1⟩

theorem position_of_ties
    (tie : ∀ i ≤ 5, M.t.table.tie (point M.t S i) (point M.t (π₂ p) i))
    (edge : Edge M.t M.h S O) : Position M.t (π₂ p) O 5 (5+1) := by
  obtain ⟨n,w,v,fix,send,cap⟩ := edge.at_pos (lt_add_one 5) M.high
  refine ⟨n,w,v,fix.mono (tie 0 zero_le).2,?_,cap⟩
  exact fun i hi => M.t.table.tie_trans ((act_end M.t v).tie
    (M.t.table.tie_symm (tie i hi))) (send i hi)

theorem mark_extension (ok : Active M.t (coord M.t O 0) p)
    (tie : ∀ i ≤ 5, M.t.table.tie (point M.t S i) (point M.t (π₂ p) i))
    (edge : Edge M.t M.h S O) (step : Edge M.t M.h O T) :
    Marks M T S (M.L.extend (point M.t O 0) (point M.t T 0) (M.index (coord M.t O 0) p)) := by
  have installed := M.install ok (position_of_ties M tie edge)
    (position_of_ties M tie (edge.trans step)) step
  have shift := M.plan.push_index M.ready (X := point M.t O 0) (Y := point M.t T 0)
    (p := p) ok (.unit M.t (point M.t M.B M.H))
    (by simpa using M.t.table.le_of_lt (step.sep zero_le zero_le)) step.target.start
  change M.L.extend _ _ (M.index _ p) = M.index _ (ArithmeticRecord.move M.t (code M.w 0 0) p) at shift
  rw [ok.1.2] at shift
  erw [shift]
  exact mark_index M installed.1 installed.2 tie

end Window
end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
