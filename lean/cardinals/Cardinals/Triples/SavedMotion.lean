module

public import Cardinals.Triples.SavedCut

/-!
# Action on a saved column up to tied representatives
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
namespace Wide

variable {L : Labels (carrier w)}

theorem move_eq (hp : Basic w h p) (hq : Target t h f p q) (hf : f ∈ actions w)
    (baseEq : L.val = base w) : move t h f p = move t h (code w 0 0) q := by
  obtain ⟨j,rfl⟩ := (action_iff (t := t) baseEq).mp hf
  have same (a b z : V) (ha : a ∈ carrier w) (hb' : b ∈ carrier w) (hz : z ∈ carrier w)
      (e : level w (zget (code w j.length j.code) a) b) :
      level w (zget (code w j.length j.code) a) z ↔ level w (zget (code w 0 0) b) z := by
    rw [at_unit (t := t) hb']
    have eq := (at_action j ⟨_,ha⟩ hb').mp e
    refine (at_action j ⟨a,ha⟩ hz).trans (Iff.trans ?_ (t.rep.tied ⟨b,hb'⟩ ⟨z,hz⟩).symm)
    exact ⟨t.table.tie_trans (t.table.tie_symm eq),t.table.tie_trans eq⟩
  unfold move
  apply congrArg ArithmeticRecord.pick
  funext r
  apply propext
  unfold Target
  apply and_congr_right
  intro hr
  refine and_congr (same _ _ _ hp.1 hq.1.1 hr.1 hq.2.1) ?_
  exact forall_congr' fun i => forall_congr' fun hi =>
    same _ _ _ (point t _ _).property (point t _ _).property (point t _ _).property (hq.2.2 i hi)

theorem target_comp (hp : Basic w h p) (hq : Target t h f p q) (hr : Target t h g q r)
    (hf : f ∈ actions w) (hg : g ∈ actions w) (comp : Composite w f g c)
    (baseEq : L.val = base w) : Target t h c p r := by
  obtain ⟨j,rfl⟩ := (action_iff (t := t) baseEq).mp hf
  obtain ⟨k,rfl⟩ := (action_iff (t := t) baseEq).mp hg
  have step (a b z : V) (ha : a ∈ carrier w) (hb' : b ∈ carrier w) (hz : z ∈ carrier w)
      (e : level w (zget (code w j.length j.code) a) b)
      (d : level w (zget (code w k.length k.code) b) z) : level w (zget c a) z := by
    have l := (at_action j ⟨a,ha⟩ hb').mp e
    have m := (at_action k ⟨b,hb'⟩ hz).mp d
    rw [comp a ha]
    change level w (zget (code w k.length k.code) (zget (code w j.length j.code) (⟨a,ha⟩ : Labels (carrier w)))) z
    rw [eval_action j ⟨a,ha⟩,eval_action k (j.fn ⟨a,ha⟩)]
    exact (t.rep.tied (k.fn (j.fn ⟨a,ha⟩)) ⟨z,hz⟩).mpr (t.table.tie_trans (k.map.tie l) m)
  refine ⟨hr.1,step _ _ _ hp.1 hq.1.1 hr.1.1 hq.2.1 hr.2.1,?_⟩
  exact fun i hi => step _ _ _ (point t _ _).property (point t _ _).property
    (point t _ _).property (hq.2.2 i hi) (hr.2.2 i hi)

end Wide
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
