module

public import Cardinals.Triples.ArithExact

/-!
# Installation needs just one edge after an eligible start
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

theorem first (S p : V) : D.plan.first.K.holds S p := by
  rintro ⟨_,_,_,_,_,bit⟩
  obtain ⟨_,U,u,_,_,col,_,ok,_,yes⟩ := bit
  exact D.no_pair (S := U) (p := u) ok (col.truncate D.plan.short) yes

theorem second (ok : Active D.t (coord D.t S 0) p) :
    (doubleReject D.plan.guard D.plan.pos D.plan.neg).K.holds S p := by
  rintro ⟨j,U,_,dst,send,hit⟩
  have good := D.plan.dom.push_valid j (x := point D.t S 0) (a := p)
    ok (send 0 zero_le).1 dst.start
  exact D.no_denials (S := U) good (dst.truncate (lt_add_one _).le) hit

theorem install (ok : Active D.t (coord D.t S 0) p)
    (atS : Position D.t (π₂ p) S 5 (5+1))
    (atT : Position D.t (π₂ p) T 5 (5+1)) (step : Edge D.t D.h S T) :
    Active D.t (coord D.t T 0) p ∧ D.E.holds T (D.index (coord D.t T 0) p) := by
  have le := D.t.table.le_of_lt (step.sep zero_le zero_le)
  have high := (lt_add_one (5 : V)).le.trans D.high
  have saved := D.second (S := S) ok
  have bit := D.plan.head.write (P := (doubleReject D.plan.guard D.plan.pos D.plan.neg).K)
    (a := p) D.plan.mid atS step high ok saved
  have dst := D.plan.dom.extend_valid (x := point D.t S 0) (a := p) ok le step.target.start
  have same : D.plan.dom.extend (point D.t S 0) (point D.t T 0) p = p := ok.1.2
  rw [same] at bit dst
  exact ⟨dst,(D.plan.qualify D.ready (S := T) dst).mpr ⟨⟨D.first _ _,bit⟩,atT⟩⟩


end Trial

end ArithmeticRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
