module

public import Cardinals.Triples.ArithSeed

/-!
# Agreement on all pairs, including both rank-three denials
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

theorem deny (ok : Active D.t (coord D.t S 0) p) (hz : D.K.valid (point D.t S 0) z) :
    (D.rows.pos.K.holds S ⟪D.index (coord D.t S 0) p,z⟫ ↔ D.signs.pos.K.holds S z) ∧
    (D.rows.neg.K.holds S ⟪D.index (coord D.t S 0) p,z⟫ ↔ D.signs.neg.K.holds S z) := by
  have moved (j : Action D.t (point D.t D.B D.H)) (U : V)
      (col : Column D.t (1+1+1) U) (send : j.Sends (1+1+1) S U) :=
    D.exact_at (S := U)
      (p := D.plan.dom.push j (point D.t S 0) (point D.t U 0) p)
      (D.plan.dom.push_valid j (x := point D.t S 0) (a := p) ok (send 0 zero_le).1 col.start)
      (D.K.push_valid j hz (send 0 zero_le).1 col.start) (col.truncate (lt_add_one _).le)
  have denied := D.plan.denials (S := S) (p := p) D.ready.meaning ok (D.admit ok).2.1 hz
  constructor
  · refine denied.1.trans ?_
    apply Plan.rejection
    intro j U col send
    rw [Slots.prod_push]
    exact (moved j U col send).1
  refine denied.2.trans ?_
  apply Plan.rejection
  intro j U col send
  rw [Slots.prod_push]
  exact (moved j U col send).2

def Exact (S a : V) :=
  ∀ z, D.K.valid (point D.t S 0) z →
    (D.rows.pos.holds S ⟪a,z⟫ ↔ D.truth z) ∧
    (D.rows.neg.holds S ⟪a,z⟫ ↔ ¬D.truth z) ∧
    (D.rows.pos.K.holds S ⟪a,z⟫ ↔ D.signs.pos.K.holds S z) ∧
    (D.rows.neg.K.holds S ⟪a,z⟫ ↔ D.signs.neg.K.holds S z)

theorem exact_index (ok : Active D.t (coord D.t S 0) p) (col : Column D.t (1+1) S) :
    D.Exact S (D.index (coord D.t S 0) p) := by
  intro z hz
  have hit := D.reads ok hz col
  exact ⟨hit.1,hit.2,D.deny ok hz⟩

theorem exact_image (ok : Active D.t (coord D.t S 0) p)
    (j : Action D.t (point D.t D.B D.H)) (col : Column D.t (1+1) U)
    (le : D.t.table.le (j.fn (point D.t S 0)) (point D.t U 0)) :
    D.Exact U (D.L.push j (point D.t S 0) (point D.t U 0) (D.index (coord D.t S 0) p)) := by
  have eq : D.L.push j (point D.t S 0) (point D.t U 0) (D.index (coord D.t S 0) p) =
      D.index (coord D.t U 0) (D.plan.dom.push j (point D.t S 0) (point D.t U 0) p) :=
    D.plan.push_index D.ready ok j le col.start
  rw [eq]
  exact D.exact_index (D.plan.dom.push_valid j (x := point D.t S 0) (a := p)
    ok le col.start) col


end Trial

end ArithmeticRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
