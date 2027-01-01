module

public import Cardinals.Triples.SavedTransport

/-!
# Transport of the stored entries through the strict boundary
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

theorem transport (ok : P.valid x p) (live : Live P.D.w f x y)
    (time : level P.D.w (zget f x) y) (tag : i = 2 ∨ i = 3)
    (hit : ⟪i,r,s,u,v⟫ ∈ data (P.layout.template x p))
    (hm : m ∈ carrier P.D.w) (hn : n ∈ carrier P.D.w) (vn : n ≠ unit P.D.w)
    (rm : level P.D.w (zget f r) m) (sn : leq P.D.w (zget f s) n) :
    Answer P.D.w (P.layout.template y (P.shift f p)) i
      ⟪m,n,jump P.D.w f x y u,jump P.D.w f x y v⟫ := by
  rw [P.table,P.tagged tag] at hit
  let X : Labels (carrier P.D.w) := ⟨x,ok.1.1.1.1⟩
  let Y : Labels (carrier P.D.w) := ⟨y,live.2.1⟩
  let R : Labels (carrier P.D.w) := ⟨r,hit.1⟩
  let S : Labels (carrier P.D.w) := ⟨s,hit.2.1⟩
  let M : Labels (carrier P.D.w) := ⟨m,hm⟩
  let N : Labels (carrier P.D.w) := ⟨n,hn⟩
  obtain ⟨j,rfl,le,vis⟩ := Plan.action (hb := P.D.hb) (X := X) (Y := Y) live
  let F := code P.D.w j.length j.code
  have xy : P.D.t.table.tie (j.fn X) Y := (at_action j X Y.property).mp time
  have key : P.D.t.table.tie (j.fn R) M := (at_action j R M.property).mp rm
  rw [eval_action j S] at sn
  have fin := (P.D.t.rep.le (j.fn S) N).mp sn
  have good : P.D.K.valid X ⟪u,v⟫ := hit.2.2.1
  let z := P.D.K.push j X Y ⟪u,v⟫
  have low : P.D.lower (face (P.shift F p)) z := by
    rw [P.shift_face]
    apply (P.D.outside _ _ _).mp
    exact mt (P.D.layout.outside_iff P.D.fields (X := X) (Y := Y) (p := face p)
      ok.1 good j le vis).mp ((P.D.outside _ _ _).mpr hit.2.2.2.1)
  have yes : P.answers Y (P.shift F p) M N z i := by
    have mv (A : P.Test) := P.mark_image A ok good j xy vis key fin (fun e => vn (congrArg Subtype.val e))
    exact hit.2.2.2.2.imp (fun h => ⟨h.1,mv _ h.2⟩) (fun h => ⟨h.1,mv _ h.2⟩)
  have ans : Answer P.D.w (P.layout.template y (P.shift F p)) i ⟪m,n,z⟫ := by
    right
    simp only [pi₂_pair,Outside,P.address,P.table,P.tagged tag]
    exact ⟨low,hm,hn,P.D.K.push_valid j good le vis,low,yes⟩
  have e : z = ⟪P.D.L.push j X Y u,P.D.L.push j X Y v⟫ := Slots.prod_push P.D.L P.D.L j X Y u v
  rw [e] at ans
  exact ans

end Job
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
