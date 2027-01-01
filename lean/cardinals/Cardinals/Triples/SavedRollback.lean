module

public import Cardinals.Triples.SavedIncrease

/-!
# Pull back an image record at the same future query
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

theorem mark_back (N : P.Test) (ok : P.valid x p) (act : P.Act)
    (live : Live P.D.w (code P.D.w act.length act.code) x y)
    (fix : P.D.t.table.Fix act.fn (P.cut p))
    (hit : P.mark N y (P.shift (code P.D.w act.length act.code) p) r s z) :
    P.mark N y p r s z := by
  obtain ⟨T,col,tx,key,cap,rd⟩ := hit
  obtain ⟨next,moved⟩ := P.step ok act live
  refine ⟨T,col,tx,key,cap,?_⟩
  apply OnePair.Read.rollback_source act fix (ok.2.2.2.1.truncate P.rh.le) ok.2.2.2.2
    (next.2.2.2.1.source.truncate P.rh.le) (moved.first.mono P.rh.le)
    (moved.last.mono P.rh.le) (le_self_add.trans P.ir)
  have tie : P.D.t.table.tie (act.fn (P.cut p))
      (P.cut (P.shift (code P.D.w act.length act.code) p)) := moved.cell 0 zero_le
  unfold Job.read at rd
  rw [moved.param] at rd
  obtain ⟨w,fixed,loc,bd,no⟩ := rd
  exact ⟨w,fixed.mono tie.1,loc,bd,no⟩

theorem old (ok : P.valid x p) (live : Live P.D.w f x y)
    (fix : Fixes P.D.w f (P.cut p)) (tag : i = 2 ∨ i = 3)
    (hu : P.D.pool.valid P.D.w y u) (hv : P.D.pool.valid P.D.w y v)
    (low : ¬Outside P.D.w (P.layout.template x p) ⟪u,v⟫)
    (yes : Answer P.D.w (P.layout.template y (P.shift f p)) i ⟪r,s,u,v⟫) :
    Answer P.D.w (P.layout.template y (P.shift (code P.D.w 0 0) p)) i ⟪r,s,u,v⟫ := by
  have valid : P.D.K.valid y ⟪u,v⟫ := (P.D.L.prod_valid P.D.L _ u v).mpr ⟨hu,hv⟩
  have no : ¬Outside P.D.w (P.layout.template y (P.shift f p)) ⟪u,v⟫ := by
    have e := P.D.plan.outside_fixed P.D.fields ok.1 live fix valid
    rw [Outside,P.address,P.shift_face]
    rw [Outside,P.address] at low
    change Outside P.D.w (P.D.layout.template y (ArithmeticRecord.move P.D.t f (face p))) ⟪u,v⟫ ↔
      Outside P.D.w (P.D.layout.template x (face p)) ⟪u,v⟫ at e
    simp only [Outside,P.D.address] at e
    exact mt e.mp low
  simp only [Answer,pi₂_pair] at yes
  have hit := (yes.resolve_left (fun h => no h.1)).2
  rw [P.table,P.tagged tag] at hit
  rw [P.unit_shift ok]
  have range : P.D.lower (face p) ⟪u,v⟫ := by
    rw [Outside,P.address] at low
    exact low
  right
  simp only [Outside,pi₂_pair,P.address,P.table,P.tagged tag]
  refine ⟨?_,hit.1,hit.2.1,valid,range,?_⟩
  · simpa only [Trial.lower,pi₂_pair] using range
  obtain ⟨act,rfl⟩ := (action_iff (t := P.D.t) P.D.hb).mp live.1
  have ff : P.D.t.table.Fix act.fn (P.cut p) := by
    intro z hz
    exact (at_action act z z.property).mp
      (fix _ z.property (fun l => hz ((P.D.t.rep.le (P.cut p) z).mp l)))
  exact hit.2.2.2.2.imp (fun h => ⟨h.1,P.mark_back _ ok act live ff h.2⟩)
    (fun h => ⟨h.1,P.mark_back _ ok act live ff h.2⟩)

end Job
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
