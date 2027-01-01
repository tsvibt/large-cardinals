module

public import Cardinals.Triples.ArithBits

/-!
# Construct a record from two edges and one lower boundary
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
namespace ArithmeticRecord
open Records OnePair
variable {w B H h x y z u v a p q i j r s f g c b X Y S T U A : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w}
namespace Trial
variable (D : Trial V)

def seed (b A : V) := move D.t (code D.w 0 0) ⟪b,clip D.w 5 A⟫

theorem seed_ok (b : Labels (carrier D.w))
    (large : D.t.table.lt (point D.t D.B D.H) b)
    (below : D.t.table.lt b (point D.t A 0)) (edge : Edge D.t D.h A S) :
    Active D.t (coord D.t S 0) (D.seed b A) ∧
    Position D.t (π₂ (D.seed b A)) S 5 (5+1) := by
  have high := (lt_add_one (5 : V)).le.trans D.high
  let x := point D.t S 0
  let p := ⟪b.val,clip D.w 5 A⟫
  have raw : ReadyAt D.t x p := by
    simp only [ReadyAt,Basic,p,pi₁_pair,pi₂_pair,atPos,coord]
    rw [point_clip (r := 5) (edge.source.truncate high) zero_le,
        point_clip (r := 5) (edge.source.truncate high) le_rfl,← D.hb]
    exact ⟨x.property,⟨b.property,clean_clip (edge.source.truncate high)⟩,
      fun h => large ((D.t.rep.le b (point D.t D.B D.H)).mp h),fun h => below ((D.t.rep.le (point D.t A 0) b).mp h),
      fun h => edge.sep high zero_le ((D.t.rep.le x (point D.t A 5)).mp h)⟩
  let j := Action.unit D.t (point D.t D.B D.H)
  have live := live_of D.hb j (x := x) (y := x)
    (by rw [show j.fn x = x from Action.unit_apply _ _ _]; exact D.t.table.le_refl x)
    edge.target.start
  obtain ⟨target,ok⟩ := raw.push D.hb live
  have eq (i : V) (hi : i ≤ 5) :
      D.t.table.tie (point D.t A i) (point D.t (π₂ (D.seed b A)) i) := by
    have e := (at_action j (point D.t (π₂ p) i)
      (point D.t (π₂ (D.seed b A)) i).property).mp (target.2.2 i hi)
    simpa only [j,p,Action.unit_apply,pi₂_pair,point_clip (edge.source.truncate high) hi] using e
  refine ⟨⟨ok,fun e => edge.target.start (Subtype.ext e)⟩,?_⟩
  obtain ⟨n,w,v,fix,send,cap⟩ := edge.at_pos (lt_add_one 5) D.high
  refine ⟨n,w,v,fix.mono (eq 0 zero_le).2,?_,cap⟩
  exact fun i hi => D.t.table.tie_trans ((act_end D.t v).tie (D.t.table.tie_symm (eq i hi))) (send i hi)

theorem planted (b : Labels (carrier D.w))
    (large : D.t.table.lt (point D.t D.B D.H) b)
    (below : D.t.table.lt b (point D.t A 0)) (edge : Edge D.t D.h A S)
    (step : Edge D.t D.h S T) :
    Active D.t (coord D.t T 0) (D.seed b A) ∧
    D.E.holds T (D.index (coord D.t T 0) (D.seed b A)) := by
  obtain ⟨ok,atS⟩ := D.seed_ok b large below edge
  exact D.install ok atS (D.seed_ok b large below (edge.trans step)).2 step


end Trial

end ArithmeticRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
