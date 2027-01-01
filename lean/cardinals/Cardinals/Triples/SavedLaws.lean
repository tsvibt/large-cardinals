module

public import Cardinals.Triples.SavedShift

/-!
# Fixing and composing the packed history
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

theorem stationary (ok : P.valid x p) (live : Live P.D.w f x y) (fix : Fixes P.D.w f x) :
    P.shift f p = p := by
  have a := ok.1.1.1
  have o := ok.2.1.1.1
  have d := ok.2.2.1.1.1
  have la : face (P.shift f p) = face p := by
    rw [P.shift_face,fixed_at (hb := P.D.hb) a live.1 a.1 a.2.2.2.2 fix,ok.1.1.2]
  have lo : before (P.shift f p) = before p := by
    rw [P.shift_before,Wide.fixed_at (hb := P.D.hb) o live.1 o.1 o.2.2.2.2 fix,ok.2.1.1.2]
  have ld : after (P.shift f p) = after p := by
    rw [P.shift_after,Wide.fixed_at (hb := P.D.hb) d live.1 d.1 d.2.2.2.2 fix,ok.2.2.1.1.2]
  refine Job.ext la lo ld ?_
  obtain ⟨j,rfl⟩ := (action_iff (t := P.D.t) P.D.hb).mp live.1
  have eq : P.atLeft (P.shift (code P.D.w j.length j.code) p) = P.atLeft p := by
    unfold atLeft left
    rw [lo]
  have bound : P.D.t.table.lt (P.atLeft p) (⟨x,a.1⟩ : Labels (carrier P.D.w)) := o.below 0 zero_le
  have ff : P.D.t.table.Fix j.fn (P.atLeft p) := by
    intro z small
    have e := P.D.t.table.lt_trans small bound
    exact (at_action j z z.property).mp
      (fix _ z.property (fun l => e ((P.D.t.rep.le ⟨x,a.1⟩ z).mp l)))
  have st := (P.step ok j live).2
  have go : P.D.t.table.tie (j.fn (P.atLeft p))
      (P.atLeft (P.shift (code P.D.w j.length j.code) p)) := st.first 0 zero_le
  rw [eq] at go
  rw [st.param,eq]
  have vis := ok.2.2.2.1.source.start
  exact (P.F.push_fixed j (x := P.atLeft p) (y := P.atLeft p) ok.2.2.2.2 ff go.1 vis).trans
    (P.F.extend_tied (x := P.atLeft p) (y := P.atLeft p) ok.2.2.2.2 (P.D.t.table.tie_refl _) vis)

theorem still (ok : P.valid x p) (live : Live P.D.w f x y) (back : leq P.D.w y x) :
    P.shift f p = p := by
  let X : Labels (carrier P.D.w) := ⟨x,ok.1.1.1.1⟩
  let Y : Labels (carrier P.D.w) := ⟨y,live.2.1⟩
  obtain ⟨j,eq,le,vy⟩ := Plan.action (hb := P.D.hb) (X := X) (Y := Y) live
  have fix : Fixes P.D.w f x := by
    rw [eq]
    exact return_action j X Y le vy back
  exact P.stationary ok live fix

theorem unit_shift (ok : P.valid x p) : P.shift (code P.D.w 0 0) p = p := by
  let X : Labels (carrier P.D.w) := ⟨x,ok.1.1.1.1⟩
  let j := Action.unit P.D.t (point P.D.t P.D.B P.D.H)
  have vis : X ≠ P.D.t.table.e := fun e => ok.1.2 (congrArg Subtype.val e)
  have le : P.D.t.table.le (j.fn X) X := by rw [Action.unit_apply]; exact P.D.t.table.le_refl _
  have live := live_of P.D.hb j (x := X) (y := X) le vis
  exact P.still (x := x) (y := x) (f := code P.D.w 0 0) ok live (P.D.t.2.1 _ X.property).2.2

end Job
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
