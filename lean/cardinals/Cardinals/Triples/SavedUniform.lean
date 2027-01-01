module

public import Cardinals.Triples.SavedReadback

/-!
# Uniform two-sided existential records in every PA model satisfying F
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

namespace Common
open Signs
variable (D : Trial V)

/-- The same installation and observation columns work for all the inputs.
Witnesses can lie above the entire input interval. -/
def Realizes (R : V → V → Prop) (n T W : V) :=
  Available D.t D.H D.h D.B T ∧ Available D.t D.H D.h D.B W ∧
  (∀ x ≤ n, ∃ u, D.Number T x u ∧ D.Number W x (send D T W u)) ∧
  ∀ k ≤ n, ∃ q i, D.Number T k q ∧ (job D).Deployed (unary 0) T q i ∧
    D.L.valid (point D.t W 0) (send D T W i) ∧ D.E.holds W (send D T W i) ∧
    ∀ x ≤ n, ∀ y ≤ n, ∀ u v, D.Number T x u → D.Number T y v →
      (D.rows.pos.holds W ⟪send D T W i,send D T W u,send D T W v⟫ ↔
        ∃ b, R k b ∧ R x b ∧ R y b) ∧
      (D.rows.neg.holds W ⟪send D T W i,send D T W u,send D T W v⟫ ↔
        ¬∃ b, R k b ∧ R x b ∧ R y b)

theorem realize (support : Supports D T W s) (large : n ≤ s)
    (bound : ∀ k ≤ n, ∀ x ≤ n, ∀ y ≤ n, Enough D.rel s k x y) : Realizes D D.rel n T W := by
  have path := support.2.1
  have go := path.edge
  refine ⟨support.1,support.1.next go,?_,?_⟩
  · intro x small
    obtain ⟨u,hu⟩ := support.2.2.2.1 _ (small.trans large)
    exact ⟨u,hu,send_number D support hu⟩
  intro k small
  obtain ⟨q,i,hq,record⟩ := support.2.2.2.2 _ (small.trans large)
  have good := D.L.extend_valid record.1.1 (D.t.table.le_of_lt (go.sep zero_le zero_le))
    path.target.start
  have full := D.E.pass go D.high support.1.start record.1.1 record.1.2.1
  exact ⟨q,i,hq,record,good,full,fun x hx y hy _ _ hu hv =>
    readback D support record hq hu hv (bound k small x hx y hy)⟩

theorem uniform (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (h n : V) (high : 5+1 ≤ h) :
    ∃ (D : Trial V) (T W : V), D.rel = R ∧ D.H = h ∧ D.h = h ∧ Realizes D R n T W := by
  obtain ⟨s,large,bound⟩ := enough R ar n
  obtain ⟨D,T,W,eq,ht,high',support⟩ := in_model model R ar h s high
  refine ⟨D,T,W,eq,ht,high',?_⟩
  rw [← eq] at bound ⊢
  exact realize D support large bound

end Common

end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
