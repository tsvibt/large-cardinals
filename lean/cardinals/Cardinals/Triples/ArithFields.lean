module

public import Cardinals.Triples.ArithOrder

/-!
# Admission of every arithmetic record under the full screening policy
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

theorem fields : D.layout.Fields where
  strict := by
    intro x p ok
    change Active D.t x p at ok
    rw [D.top]
    have r := ok.1.1
    have lt := D.t.table.lt_of_lt_of_le
      (D.t.table.lt_trans (r.above D.hb) r.gap) (r.col.mono zero_le le_rfl)
    intro bad
    exact lt ((D.t.rep.le (point D.t (π₂ p) 5) (point D.t D.B D.H)).mp (by rw [D.hb]; exact bad))
  address := by
    intro x p ok
    rw [D.address]
    exact ok.1.1.2.1.1
  lower := by
    intro x p ok
    rw [D.address]
    exact ok.1.1.2.2.2.1
  prefixColumn := fun _ _ ok => (show Active D.t _ _ from ok).1.1.col
  prefixField := fun x p _ => D.spine x p
  origin := fun x p _ => D.origin x p
  last := by
    intro x p _
    rw [D.top]
    have self := (D.t.2.1 _ (point D.t (π₂ p) 5).property).2.2
    exact ⟨self,self⟩
  metadata := fun _ _ ok _ => D.fits ok _
  support := by
    intro x p _ i r s u v tag hit
    rw [D.table,D.tagged tag] at hit
    have valid := (D.L.prod_valid D.L _ _ _).mp hit.2.2.1
    exact ⟨hit.1,hit.2.1,valid.1,valid.2,(D.outside _ _ _).mpr hit.2.2.2.1⟩
  boundary_move := by
    intro x p ok f y live
    change Active D.t x p at ok
    rw [D.address,D.address]
    have eq := (ok.1.1.push D.hb live).1.2.1
    exact ⟨eq.2,eq.1⟩
  same_cell := by
    intro x p ok f y live i hi big fix
    change Active D.t x p at ok
    rw [D.top] at big
    have eq : D.layout.src.move f p = D.layout.src.move (code D.w 0 0) p :=
      fixed_at (hb := D.hb) ok.1.1 live.1 hi big fix
    rw [eq]
    exact ⟨rfl,fun _ _ => Iff.rfl⟩
  transport := fun _ _ ok _ _ live _ _ _ _ _ _ tag hit _ _ hm hn _ _ _ =>
    D.send_hit ok live tag hit hm hn
  increase := fun _ _ ok _ _ _ _ _ tag hit _ _ => D.increase ok tag hit
  old := fun _ _ ok _ _ live _ fix _ _ _ _ _ tag => D.old ok live fix tag

def plan := D.layout.compile D.fields

theorem ready : D.plan.Ready := D.layout.ready_plain D.fields

def index := D.plan.index

theorem index_def : ℒₒᵣ-function₂ D.index := D.plan.index_def

theorem admit (ok : Active D.t x p) :
    D.L.valid x (D.index x p) ∧ D.plan.Represents x p (D.index x p) ∧
    ¬leq D.w (π₁ (D.index x p)) (base D.w) :=
  ⟨(D.plan.admit D.ready ok).1,(D.plan.admit D.ready ok).2,D.plan.positive_index D.ready ok⟩


end Trial

end ArithmeticRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
