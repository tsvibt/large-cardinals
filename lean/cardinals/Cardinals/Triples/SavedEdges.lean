module

public import Cardinals.Triples.SavedFixed

/-!
# Send full edges through the chosen representatives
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

variable {L : Labels (carrier w)} {E : Action t L}

theorem send_edge (edge : Edge t h S T) (left : Column t h U) (right : Column t h W)
    (l : E.Sends h S U) (r : E.Sends h T W) : Edge t h U W := by
  obtain ⟨M,hm⟩ := edge.source.exists_image E.allowed.1
  obtain ⟨N,hn⟩ := edge.target.exists_image E.allowed.1
  have e := edge.image E.allowed.1 hm hn (r.live right)
  refine (e.change_source left ?_).change_target right ?_
  · intro i hi
    rw [hm i hi]
    exact l i hi
  intro i hi
  rw [hn i hi]
  exact r i hi

theorem send_avail (av : Available t H h B S) (start : Column t H B)
    (dst : Column t h U) {j : Action t (point t B H)} (go : j.Sends h S U) :
    Available t H h B U := by
  have keep : j.Sends h B B := fun i hi => j.fixed _ (start.mono (hi.trans av.height) le_rfl)
  exact ⟨av.height,t.table.lt_of_lt_of_le av.start
    (t.table.le_trans (j.grows _) (go 0 zero_le).1),send_edge av.edge av.edge.source dst keep go⟩

theorem raise_edge (edge : Edge t h S T) (dst : Column t h U) (up : Raised t h T U)
    (pos : 0 < h) : Edge t h S U where
  source := edge.source
  target := dst
  gap := t.table.lt_of_lt_of_le edge.gap (up.earlier 0 pos).1
  at_pos := by
    intro i j ij jh
    obtain ⟨n,v,d,fix,send,cap⟩ := edge.at_pos ij jh
    refine ⟨n,v,d,fix,fun k ki => t.table.tie_trans (send k ki)
      (up.earlier k (ki.trans_lt (ij.trans_le jh))),?_⟩
    exact t.table.le_trans ((act_end t d).le (up.earlier i (ij.trans_le jh)).2)
      (t.table.le_trans cap (up.mono jh))

theorem Wide.sent (ok : Wide.Active t h x p) (e : (point t B H).val = base w)
    (j : Action t (point t B H)) (live : Live w (code w j.length j.code) x y) :
    j.Sends h (π₂ p) (π₂ (Wide.move t h (code w j.length j.code) p)) := by
  intro i hi
  exact (at_action j (point t (π₂ p) i) (point t (π₂ (Wide.move t h (code w j.length j.code) p)) i).property).mp
    ((ok.1.1.push e live).1.2.2 i hi)

end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
