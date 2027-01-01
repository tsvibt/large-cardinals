module

public import Cardinals.Triples.SavedLaws

/-!
# Literal composition of the parameter slot and both columns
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

theorem comp (ok : P.valid x p) (l : Live P.D.w f x y) (u : Live P.D.w g y z)
    (hc : c ∈ actions P.D.w) (law : Composite P.D.w f g c) :
    P.shift g (P.shift f p) = P.shift c p := by
  have a : face (P.shift g (P.shift f p)) = face (P.shift c p) := by
    simp only [P.shift_face]
    exact ArithmeticRecord.compose (hb := P.D.hb) ok.1.1 l u hc law
  have o : before (P.shift g (P.shift f p)) = before (P.shift c p) := by
    simp only [P.shift_before]
    exact Wide.compose (hb := P.D.hb) ok.2.1.1 l u hc law
  have d : after (P.shift g (P.shift f p)) = after (P.shift c p) := by
    simp only [P.shift_after]
    exact Wide.compose (hb := P.D.hb) ok.2.2.1.1 l u hc law
  refine Job.ext a o d ?_
  have eq : P.atLeft (P.shift g (P.shift f p)) = P.atLeft (P.shift c p) := by
    unfold atLeft left
    rw [o]
  let X : Labels (carrier P.D.w) := ⟨x,ok.1.1.1.1⟩
  let Y : Labels (carrier P.D.w) := ⟨y,l.2.1⟩
  let Z : Labels (carrier P.D.w) := ⟨z,u.2.1⟩
  obtain ⟨j,rfl,hj,_⟩ := Plan.action (hb := P.D.hb) (X := X) (Y := Y) l
  obtain ⟨k,rfl,hk,vz⟩ := Plan.action (hb := P.D.hb) (X := Y) (Y := Z) u
  obtain ⟨i,rfl⟩ := (action_iff (t := P.D.t) P.D.hb).mp hc
  have same : i.fn = k.fn ∘ j.fn := by
    funext b
    apply Subtype.ext
    have e := law b b.property
    rw [eval_action i b,eval_action j b,eval_action k (j.fn b)] at e
    exact e
  have reach : P.D.t.table.le (i.fn X) Z := by
    rw [same]
    exact P.D.t.table.le_trans (k.map.le hj) hk
  obtain ⟨next,e⟩ := P.step ok j l
  obtain ⟨last,d⟩ := P.step next k u
  have direct := (P.step ok i (live_of P.D.hb i (x := X) (y := Z) reach vz)).2
  rw [d.param,e.param,direct.param,← eq]
  exact P.F.compose j k i (P.atLeft p) (P.atLeft (P.shift (code P.D.w j.length j.code) p))
    (P.atLeft (P.shift (code P.D.w k.length k.code) (P.shift (code P.D.w j.length j.code) p)))
    (arg p) same ok.2.2.2.2 (e.first 0 zero_le).1
    next.2.2.2.1.source.start (d.first 0 zero_le).1 last.2.2.2.1.source.start

end Job
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
