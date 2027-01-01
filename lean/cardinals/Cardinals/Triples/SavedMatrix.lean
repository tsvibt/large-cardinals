module

public import Cardinals.Triples.SavedLabel

/-!
# A common numerical witness for the parameter and two arguments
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

abbrev env := D.L.prod D.K
abbrev body := (env D).prod D.L

def matrix (a : V) :=
  D.truth ⟪π₁ (π₁ a),π₂ a⟫ ∧ D.truth ⟪π₁ (π₂ (π₁ a)),π₂ a⟫ ∧
    D.truth ⟪π₂ (π₂ (π₁ a)),π₂ a⟫

theorem matrix_def : ℒₒᵣ-predicate (matrix D) := by
  have := D.truth_def
  unfold matrix
  apply Definable.and
  · apply DefinablePred.comp (P := D.truth)
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply Definable.and
  · apply DefinablePred.comp (P := D.truth)
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₁.comp (F := pi₂)
      apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinablePred.comp (P := D.truth)
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

theorem stable {X Y : Labels (carrier D.w)} (ha : (body D).valid X a)
    (j : Action D.t (point D.t D.B D.H)) (le : D.t.table.le (j.fn X) Y)
    (vis : Y ≠ D.t.table.e) : matrix D ((body D).push j X Y a) ↔ matrix D a := by
  have move (u : V) (ok : D.L.valid X u) :
      D.truth ⟪D.L.push j X Y u,D.L.push j X Y (π₂ a)⟫ ↔ D.truth ⟪u,π₂ a⟫ := by
    have pairOK : D.K.valid X ⟪u,π₂ a⟫ := (D.L.prod_valid D.L _ _ _).mpr ⟨ok,ha.2⟩
    have eq : D.truth (D.K.push j X Y ⟪u,π₂ a⟫) ↔ D.truth ⟪u,π₂ a⟫ :=
      Cell.transport_arithmetic D.t 5 D.B D.H D.hb (plain V) D.h D.rel pairOK j le vis
    simpa only [Trial.K,Cell.pairs,Cell.push_any,pi₁_pair,pi₂_pair] using eq
  simp only [matrix,body,env,Trial.K,Cell.pairs,Cell.push_any,pi₁_pair,pi₂_pair]
  exact and_congr (move _ ha.1.1) (and_congr (move _ ha.1.2.1) (move _ ha.1.2.2))

end Common

end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
