module

public import Cardinals.Triples.SavedBound

/-!
# Both raw signs agree exactly with the existential formula after transport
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

abbrev send (T W : V) := D.L.extend (point D.t T 0) (point D.t W 0)

theorem readback (support : Supports D T W s) (placed : (job D).Deployed (unary 0) T q i)
    (a0 : D.Number T k q) (a1 : D.Number T x u) (a2 : D.Number T y v)
    (bound : Enough D.rel s k x y) :
    (D.rows.pos.holds W ⟪send D T W i,send D T W u,send D T W v⟫ ↔ Has D.rel k x y) ∧
    (D.rows.neg.holds W ⟪send D T W i,send D T W u,send D T W v⟫ ↔ ¬Has D.rel k x y) := by
  have hz : D.K.valid (point D.t T 0) ⟪u,v⟫ :=
    (D.L.prod_valid D.L _ _ _).mpr ⟨a1.1,a2.1⟩
  have left : D.E.holds T (π₁ ⟪u,v⟫) := by rw [pi₁_pair]; exact a1.2.1
  have right : D.E.holds T (π₂ ⟪u,v⟫) := by rw [pi₂_pair]; exact a2.2.1
  have low : ¬Outside D.w i ⟪u,v⟫ := by
    rw [Outside,pi₁_pair,pi₂_pair,a1.2.2.1,a2.2.2.1]
    exact fun bad => bad.elim placed.1.2.2.2.1 placed.1.2.2.2.1
  obtain ⟨_,tail⟩ := support.2.2.1.2
  have agree := (job D).delivery placed support.2.1 tail hz left right low
  have eq : (job D).later T W i ⟪u,v⟫ = ⟪send D T W i,send D T W u,send D T W v⟫ :=
    congrArg (fun a => ⟪send D T W i,a⟫)
      (D.L.prod_extend D.L (point D.t T 0) (point D.t W 0) u v)
  rw [eq] at agree
  have test := signs_exact D support a0 a1 a2 bound
  have pos (h : Has D.rel k x y) := agree.1 (test.1.mpr h)
  have neg (h : ¬Has D.rel k x y) := agree.2 (test.2.mpr h)
  exact ⟨⟨fun hit => Classical.byContradiction (fun miss => (neg miss).2 hit),
    fun h => (pos h).1⟩,⟨fun miss h => (pos h).2 miss,fun h => (neg h).1⟩⟩

theorem send_number (support : Supports D T W s) (a0 : D.Number T k q) :
    D.Number W k (send D T W q) := by
  apply transport D a0 (.unit D.t (point D.t D.B D.H))
  · rw [Action.unit_apply]
    exact D.t.table.le_of_lt (support.2.1.edge.sep zero_le zero_le)
  exact support.2.1.target.start

end Common

end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
