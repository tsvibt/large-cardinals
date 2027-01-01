module

public import Cardinals.Triples.SavedRequest

/-!
# Normalize a genuine column of any height without changing its levels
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

namespace Begin
variable (D : Trial V)

def seed (k b A : V) := Wide.move D.t k (code D.w 0 0) ⟪b,clip D.w k A⟫

theorem seed_cut (k : V) (high : k ≤ D.h) (b : Labels (carrier D.w))
    (large : D.t.table.lt (point D.t D.B D.H) b)
    (below : D.t.table.lt b (point D.t A 0)) (edge : Edge D.t D.h A S) :
    Wide.Active D.t k (coord D.t S 0) (seed D k b A) ∧
    (Action.unit D.t (point D.t D.B D.H)).Sends k A (π₂ (seed D k b A)) ∧
    level D.w b (π₁ (seed D k b A)) := by
  let x := point D.t S 0
  let p := ⟪b.val,clip D.w k A⟫
  have raw : Wide.ReadyAt D.t k x p := by
    simp only [Wide.ReadyAt,Wide.Basic,p,pi₁_pair,pi₂_pair,atPos,coord]
    rw [point_clip (r := k) (edge.source.truncate high) zero_le,
        point_clip (r := k) (edge.source.truncate high) le_rfl,← D.hb]
    exact ⟨x.property,⟨b.property,clean_clip (edge.source.truncate high)⟩,
      fun h => large ((D.t.rep.le b (point D.t D.B D.H)).mp h),fun h => below ((D.t.rep.le (point D.t A 0) b).mp h),
      fun h => edge.sep high zero_le ((D.t.rep.le x (point D.t A k)).mp h)⟩
  let j := Action.unit D.t (point D.t D.B D.H)
  have live := live_of D.hb j (x := x) (y := x)
    (by rw [show j.fn x = x from Action.unit_apply _ _ _]; exact D.t.table.le_refl x)
    edge.target.start
  obtain ⟨target,ok⟩ := raw.push D.hb live
  have eq (i : V) (hi : i ≤ k) :
      D.t.table.tie (point D.t A i) (point D.t (π₂ (seed D k b A)) i) := by
    have e := (at_action j (point D.t (π₂ p) i)
      (point D.t (π₂ (seed D k b A)) i).property).mp (target.2.2 i hi)
    simpa only [j,p,Action.unit_apply,pi₂_pair,point_clip (edge.source.truncate high) hi] using e
  have lev := target.2.1
  simp only [p,pi₁_pair] at lev
  change level D.w (zget (code D.w j.length j.code) b) (π₁ (seed D k b A)) at lev
  rw [eval_action j b] at lev
  have same : level D.w b (π₁ (seed D k b A)) := by
    simpa only [j,Action.unit_apply] using lev
  refine ⟨⟨ok,fun e => edge.target.start (Subtype.ext e)⟩,?_,same⟩
  intro i hi
  rw [Action.unit_apply]
  exact eq i hi

theorem seed_ok (k : V) (high : k ≤ D.h) (b : Labels (carrier D.w))
    (large : D.t.table.lt (point D.t D.B D.H) b)
    (below : D.t.table.lt b (point D.t A 0)) (edge : Edge D.t D.h A S) :
    Wide.Active D.t k (coord D.t S 0) (seed D k b A) ∧
    (Action.unit D.t (point D.t D.B D.H)).Sends k A (π₂ (seed D k b A)) := by
  obtain ⟨ca,sa,_⟩ := seed_cut D k high b large below edge
  exact ⟨ca,sa⟩

end Begin

end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
