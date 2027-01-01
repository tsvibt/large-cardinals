module

public import Cardinals.Triples.SavedMeta

/-!
# Covariance of a stored hit including changed representatives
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

variable {L M : Labels (carrier P.D.w)}

theorem tied_valid (hz : P.D.K.valid L z) (xy : P.D.t.table.tie L M)
    (vis : M ≠ P.D.t.table.e) : P.D.K.valid M z := by
  have e := P.D.K.extend_valid hz xy.1 vis
  rwa [P.D.K.extend_tied hz xy vis] at e

theorem mark_image (N : P.Test) (ok : P.valid L p) (hz : P.D.K.valid L z)
    (act : P.Act) (xy : P.D.t.table.tie (act.fn L) M) (vis : M ≠ P.D.t.table.e)
    {r s m n : Labels (carrier P.D.w)}
    (key : P.D.t.table.tie (act.fn r) m) (fin : P.D.t.table.le (act.fn s) n)
    (vn : n ≠ P.D.t.table.e) (hit : P.mark N L p r s z) :
    P.mark N M (P.shift (code P.D.w act.length act.code) p) m n (P.D.K.push act L M z) := by
  obtain ⟨T,col,time,mid,last,read⟩ := hit
  have tl := (P.D.t.rep.tied (point P.D.t T 0) L).mp time
  have tr := (P.D.t.rep.tied (point P.D.t T 1) r).mp mid
  have ts := (P.D.t.rep.le (point P.D.t T (1+1)) s).mp last
  have cap := P.D.t.table.le_trans (act.map.le ts) fin
  obtain ⟨U,dst,send⟩ := act.image col (P.D.t.table.tie_ne_of_le cap vn)
  obtain ⟨next,moved⟩ := P.step ok act (live_of P.D.hb act xy.1 vis)
  have tz := P.tied_valid hz (P.D.t.table.tie_symm tl) col.start
  have a := P.D.t.table.tie_trans (P.D.t.table.tie_symm (send 0 zero_le))
    (P.D.t.table.tie_trans (act.map.tie tl) xy)
  have b := P.D.t.table.tie_trans (P.D.t.table.tie_symm (send 1 le_self_add))
    (P.D.t.table.tie_trans (act.map.tie tr) key)
  refine ⟨U,dst,(P.D.t.rep.tied (point P.D.t U 0) M).mpr a,(P.D.t.rep.tied (point P.D.t U 1) m).mpr b,
    (P.D.t.rep.le (point P.D.t U (1+1)) n).mpr (P.D.t.table.le_trans (send _ le_rfl).2 cap),?_⟩
  have eq : P.D.K.push act (point P.D.t T 0) (point P.D.t U 0) z = P.D.K.push act L M z := by
    rw [P.D.K.push_tied act tz (send 0 zero_le).1 dst.start a vis]
    have vl := P.D.t.table.tie_ne_of_le (P.D.t.table.le_trans (act.grows L) xy.1) vis
    have h := P.D.K.push_extend act tz tl.1 vl xy.1 vis
    rw [P.D.K.extend_tied tz tl vl] at h
    exact h.symm
  have ir : 1 ≤ P.r := le_self_add.trans P.ir
  have out := OnePair.Read.image read (P.D.t.table.lt_trans
    (ok.1.1.1.above P.D.hb) ok.1.1.1.gap) (ok.2.2.2.1.truncate P.rh.le) ok.2.2.2.2 tz
    act (next.2.2.2.1.source.truncate P.rh.le) (moved.first.mono P.rh.le)
      (moved.last.mono P.rh.le) dst send ir
  have tie : P.D.t.table.tie (act.fn (P.cut p))
      (P.cut (P.shift (code P.D.w act.length act.code) p)) := moved.cell 0 zero_le
  obtain ⟨w,fix,loc,bd,no⟩ := out
  unfold Job.read
  rw [moved.param,← eq]
  exact ⟨w,fix.mono tie.2,loc,bd,no⟩

end Job
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
