module

public import Cardinals.Triples.SavedHeader

/-!
# The parameter moves from the saved time, independently of the observation time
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

abbrev atLeft (p : V) := point P.D.t (left p) 0
abbrev cut (p : V) := point P.D.t (spine p) 0

structure Images (j : P.Act) (p q : V) : Prop where
  first : j.Sends P.D.h (left p) (left q)
  last : j.Sends P.D.h (right p) (right q)
  cell : j.Sends 5 (spine p) (spine q)
  param : arg q = P.F.push j (P.atLeft p) (P.atLeft q) (arg p)

theorem step (ok : P.valid x p) (j : P.Act) (live : Live P.D.w (code P.D.w j.length j.code) x y) :
    let q := P.shift (code P.D.w j.length j.code) p
    P.valid y q ∧ P.Images j p q := by
  let f := code P.D.w j.length j.code
  let q := P.shift f p
  have a : Active P.D.t y (face q) := by
    rw [show face q = _ from P.shift_face f p]
    exact ⟨(ok.1.1.1.push P.D.hb live).2,live.2.2.1⟩
  have o : Wide.Active P.D.t P.D.h y (before q) := by
    rw [show before q = _ from P.shift_before f p]
    exact ⟨(ok.2.1.1.1.push P.D.hb live).2,live.2.2.1⟩
  have d : Wide.Active P.D.t P.D.h y (after q) := by
    rw [show after q = _ from P.shift_after f p]
    exact ⟨(ok.2.2.1.1.1.push P.D.hb live).2,live.2.2.1⟩
  have l : j.Sends P.D.h (left p) (left q) := by
    rw [left,left,show before q = _ from P.shift_before f p]
    exact Wide.sent ok.2.1 P.D.hb j live
  have r : j.Sends P.D.h (right p) (right q) := by
    rw [right,right,show after q = _ from P.shift_after f p]
    exact Wide.sent ok.2.2.1 P.D.hb j live
  have spineMove : j.Sends 5 (spine p) (spine q) := by
    rw [spine,spine,show face q = _ from P.shift_face f p]
    intro i hi
    exact (at_action j (point P.D.t (π₂ (face p)) i)
      (point P.D.t (π₂ (ArithmeticRecord.move P.D.t f (face p))) i).property).mp
      ((ok.1.1.1.push P.D.hb live).1.2.2 i hi)
  have past := send_edge ok.2.2.2.1 o.1.1.col d.1.1.col l r
  have eq : arg q = P.F.push j (P.atLeft p) (P.atLeft q) (arg p) := by
    have e := P.using_word j (X := P.atLeft p) (Y := P.atLeft q)
      ok.2.2.2.2 (l 0 zero_le).1 past.source.start
    have t0 : left q = P.nextLeft f p := by rw [left,show before q = _ from P.shift_before f p]; rfl
    change arg q = _
    have s : arg q = P.F.send (π₁ (P.word f)) (π₂ (P.word f))
        (P.atLeft p) (P.atLeft q) (arg p) := by
      change arg q = P.F.send _ _ _ (coord P.D.t (left q) 0) _
      rw [t0]
      simp only [arg,q,shift,pi₂_pair]
      rfl
    exact s.trans e
  refine ⟨⟨a,o,d,past,?_⟩,l,r,spineMove,eq⟩
  change P.F.valid _ (arg q)
  rw [eq]
  exact P.F.push_valid j (x := P.atLeft p) (y := P.atLeft q)
    ok.2.2.2.2 (l 0 zero_le).1 past.source.start

theorem image (ok : P.valid x p) (live : Live P.D.w f x y) :
    P.valid y (P.shift f p) := by
  obtain ⟨j,rfl⟩ := (action_iff (t := P.D.t) P.D.hb).mp live.1
  exact (P.step ok j live).1

end Job
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
