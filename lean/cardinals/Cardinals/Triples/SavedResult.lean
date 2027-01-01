module

public import Cardinals.Triples.SavedBegin

/-!
# One qualified label handles all future admissible queries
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

def Result (m T q i : V) :=
  P.D.L.valid (point P.D.t T 0) i ∧ P.D.E.holds T i ∧
    ¬leq P.D.w (π₁ i) (base P.D.w) ∧ ¬leq P.D.w (boundary i) (base P.D.w) ∧
    ∀ W z, Chain P.D.t P.D.h (m+1) T W → P.D.K.valid (point P.D.t T 0) z →
      P.D.E.holds T (π₁ z) → P.D.E.holds T (π₂ z) → ¬Outside P.D.w i z →
      ∃ b : OnePair.Query V,
        (P.Y.pos.holds T ⟪q,z⟫ ↔ b.yes) ∧ (P.Y.neg.holds T ⟪q,z⟫ ↔ b.opposite) ∧
        (P.D.rows.pos.holds T ⟪i,z⟫ ↔ b.reads) ∧ (P.D.rows.pos.K.holds T ⟪i,z⟫ → b.denied)

theorem exclusions (result : P.Result m T q i) (path : Chain P.D.t P.D.h (m+1) T W)
    (hz : P.D.K.valid (point P.D.t T 0) z) (l : P.D.E.holds T (π₁ z))
    (rgt : P.D.E.holds T (π₂ z)) (low : ¬Outside P.D.w i z) :
    (P.Y.pos.holds T ⟪q,z⟫ → ¬P.D.rows.pos.K.holds T ⟪i,z⟫) ∧
    (P.Y.neg.holds T ⟪q,z⟫ → ¬P.D.rows.pos.holds T ⟪i,z⟫) := by
  obtain ⟨b,pos,neg,hit,no⟩ := result.2.2.2.2 W z path hz l rgt low
  exact ⟨fun yes fail => b.first (pos.mp yes) (no fail),
    fun opp read => b.second (hit.mp read) (neg.mp opp)⟩

theorem at_target (G : P.Program m) (front : Chain P.D.t P.D.h (m+1+1+m+1+1) S T)
    (ok : P.valid (coord P.D.t S 0) p) (past : (P.request G).past.holds S p) :
    P.Result m T (P.F.extend (point P.D.t S 0) (point P.D.t T 0)
      (P.current.get (coord P.D.t S 0) p)) (P.plan.index (coord P.D.t T 0) p) := by
  let X := point P.D.t S 0
  let Y := point P.D.t T 0
  let j := Action.unit P.D.t (point P.D.t P.D.B P.D.H)
  have le : P.D.t.table.le (j.fn X) Y := by
    rw [Action.unit_apply]
    exact P.D.t.table.le_of_lt (front.edge.sep zero_le zero_le)
  have live := live_of P.D.hb j (x := X) (y := Y) le front.target.start
  have good : P.valid (coord P.D.t T 0) (P.shift (code P.D.w 0 0) p) := P.image ok live
  rw [P.unit_shift ok] at good
  have eq : P.D.L.extend X Y (P.plan.index X p) = P.plan.index (coord P.D.t T 0) (P.shift (code P.D.w 0 0) p) :=
    P.plan.push_index P.ready (X := X) (Y := Y) ok j le front.target.start
  rw [P.unit_shift ok] at eq
  obtain ⟨_,full,reads⟩ := (P.request G).endpoint P.ready front ok past
  have data := P.admit good
  refine ⟨data.1,?_,data.2.2,?_,?_⟩
  · rw [← eq]
    exact full
  · rw [P.plan.addr (P.plan.here data.2.1)]
    change ¬leq P.D.w (boundary (P.layout.template _ _)) _
    rw [P.address]
    exact good.1.1.1.2.2.1
  rw [← eq]
  exact reads

end Job
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
