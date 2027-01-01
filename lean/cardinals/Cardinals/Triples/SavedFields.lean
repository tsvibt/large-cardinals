module

public import Cardinals.Triples.SavedRollback

/-!
# Admission of a record before any assumption about sign conflicts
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

theorem fields : P.layout.Fields where
  strict := by
    intro x p ok
    change P.valid x p at ok
    have d := P.D.fields.strict x (face p) ok.1
    rw [P.top]
    rw [P.D.top] at d
    exact d
  address := by
    intro x p ok
    change P.valid x p at ok
    rw [P.address]
    exact ok.1.1.1.2.1.1
  lower := by
    intro x p ok
    change P.valid x p at ok
    rw [P.address]
    exact ok.1.1.1.2.2.2.1
  prefixColumn := fun _ _ ok => (show P.valid _ _ from ok).1.1.1.col
  prefixField := fun x p _ => P.stored_spine x p
  origin := fun x p _ => P.origin x p
  last := by
    intro x p _
    rw [P.top]
    have self := (P.D.t.2.1 _ (point P.D.t (spine p) 5).property).2.2
    exact ⟨self,self⟩
  metadata := fun _ _ ok _ => P.fits (show P.valid _ _ from ok).1 _
  support := by
    intro x p _ i r s u v tag hit
    rw [P.table,P.tagged tag] at hit
    have valid := (P.D.L.prod_valid P.D.L _ _ _).mp hit.2.2.1
    rw [Outside,P.address]
    exact ⟨hit.1,hit.2.1,valid.1,valid.2,hit.2.2.2.1⟩
  boundary_move := by
    intro x p ok f y live
    change P.valid x p at ok
    change level _ (boundary (P.layout.template y (P.shift f p))) _
    rw [P.address,P.address,P.shift_face]
    have eq := (ok.1.1.1.push P.D.hb live).1.2.1
    exact ⟨eq.2,eq.1⟩
  same_cell := by
    intro x p ok f y live i hi big fix
    change P.valid x p at ok
    rw [P.top] at big
    have eq : face (P.layout.src.move f p) = face (P.layout.src.move (code P.D.w 0 0) p) := by
      change face (P.shift f p) = face (P.shift _ p)
      rw [P.shift_face,P.shift_face]
      exact fixed_at (hb := P.D.hb) ok.1.1.1 live.1 hi big fix
    constructor
    · rw [P.top,P.top,eq]
    intro j high
    rw [P.table,P.table,P.metadata high,P.metadata high,eq]
  transport := fun _ _ ok _ _ live time _ _ _ _ _ tag hit _ _ hm hn vn rm sn =>
    P.transport ok live time tag hit hm hn vn rm sn
  increase := fun _ _ ok _ _ _ _ _ tag hit _ _ => P.increase ok tag hit
  old := fun _ _ ok _ _ live _ fix _ _ _ _ _ tag => P.old ok live fix tag

def plan := P.layout.compile P.fields

theorem ready : P.plan.Ready := P.layout.ready_plain P.fields

theorem admit (ok : P.valid x p) :
    P.D.L.valid x (P.plan.index x p) ∧ P.plan.Represents x p (P.plan.index x p) ∧
      ¬leq P.D.w (π₁ (P.plan.index x p)) (base P.D.w) :=
  ⟨(P.plan.admit P.ready ok).1,(P.plan.admit P.ready ok).2,P.plan.positive_index P.ready ok⟩

end Job
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
