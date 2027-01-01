module

public import Cardinals.Triples.SavedDelivery

/-!
# Collecting a simultaneous witness bound by internal PA induction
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

theorem collect (P : V → V → Prop) (ar : ℒₒᵣ-relation P) (n : V) :
    ∃ s, ∀ x < n, (∃ b, P x b) → ∃ b ≤ s, P x b := by
  revert n
  apply Descent.induction
  · apply Definable.exs
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    apply Definable.imp
    · apply Definable.exs
      apply DefinableRel.comp (P := P) <;> infer_instance
    apply Definable.exs
    apply Definable.and
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    apply DefinableRel.comp (P := P) <;> infer_instance
  · exact ⟨0,fun _ h => (h.not_ge zero_le).elim⟩
  intro n ih
  obtain ⟨s,all⟩ := ih
  by_cases e : ∃ b, P n b
  · obtain ⟨b,hit⟩ := e
    refine ⟨max s b,fun x small ex => ?_⟩
    rcases (lt_succ_iff_le.mp small).lt_or_eq with l|rfl
    · obtain ⟨c,lo,ok⟩ := all x l ex
      exact ⟨c,lo.trans (le_max_left _ _),ok⟩
    exact ⟨b,le_max_right _ _,hit⟩
  refine ⟨s,fun x small ex => ?_⟩
  rcases (lt_succ_iff_le.mp small).lt_or_eq with l|rfl
  · exact all x l ex
  exact (e ex).elim

theorem enough (R : V → V → Prop) (ar : ℒₒᵣ-relation R) (n : V) :
    ∃ s ≥ n, ∀ k ≤ n, ∀ x ≤ n, ∀ y ≤ n, Enough R s k x y := by
  let P := fun a b => commonValue R (π₁ a) (π₁ (π₂ a)) (π₂ (π₂ a)) b
  have dp : ℒₒᵣ-relation P := by
    unfold P commonValue
    apply Definable.and
    · apply DefinableRel.comp (P := R)
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := R)
      · apply DefinableFunction₁.comp (F := pi₁)
        apply DefinableFunction₁.comp (F := pi₂); infer_instance
      infer_instance
    apply DefinableRel.comp (P := R)
    · apply DefinableFunction₁.comp (F := pi₂)
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    infer_instance
  obtain ⟨s,all⟩ := collect P dp (⟪n,n,n⟫+1)
  refine ⟨max s n,le_max_right _ _,fun k hk x hx y hy ex => ?_⟩
  have lt : ⟪k,x,y⟫ < ⟪n,n,n⟫+1 := lt_succ_iff_le.mpr (pair_le_pair hk (pair_le_pair hx hy))
  have get := all _ lt
  simp only [P,pi₁_pair,pi₂_pair] at get
  obtain ⟨b,small,hit⟩ := get ex
  exact ⟨b,small.trans (le_max_left _ _),hit⟩

end Common

end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
