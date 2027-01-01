module

public import Cardinals.Triples.TupleLookup

/-!
# Coordinatewise action on internal tuples

The target tuple is constructed by PA induction. The equations hold
at every index, without well-formedness assumptions on the source.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 2000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {w : V} {t : Valid false (graph w) (unit w) (carrier w)}
    {b : Labels (carrier w)} {L K : Slots t b} {r i j S U n m a u v x y z k d : V}

def actOne (L : Slots t b) (k a : V) :=
  L.send (π₁ k) (π₁ (π₂ k)) (π₁ (π₂ (π₂ k))) (π₂ (π₂ (π₂ k))) a

theorem actOne_def (L : Slots t b) : ℒₒᵣ-function₂ (actOne L) := by
  have := L.send_defined
  unfold actOne
  apply DefinableFunction₅.comp (F := L.send)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  · apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  · apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  infer_instance

theorem actOne_eq (L : Slots t b) (m u x y a : V) :
    actOne L ⟪m,u,x,y⟫ a = L.send m u x y a := by
  simp only [actOne,pi₁_pair,pi₂_pair]

def Maps (L : Slots t b) (n k a v : V) :=
  tailAt v n = 0 ∧ ∀ i < n, item v i = actOne L k (item a i)

theorem maps_def (L : Slots t b) : ℒₒᵣ-relation₄ (Maps L) := by
  have := actOne_def L
  unfold Maps
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₂.comp (F := tailAt) <;> infer_instance
    infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₂.comp (F := item) <;> infer_instance
  apply DefinableFunction₂.comp (F := actOne L)
  · infer_instance
  apply DefinableFunction₂.comp (F := item) <;> infer_instance

theorem Maps.step (h : Maps L n k (π₁ a) v) :
    Maps L (n+1) k a ⟪v,actOne L k (π₂ a)⟫ := by
  unfold Maps
  rw [tail_shift,pi₁_pair,split_all]
  refine ⟨h.1,fun j hj => ?_,?_⟩
  · rw [item_shift,item_shift a,pi₁_pair]
    exact h.2 _ hj
  rw [item_zero,item_zero,pi₂_pair]

theorem maps_exist (L : Slots t b) (k : V) :
    ∀ n : V, ∀ a, ∃ v, Maps L n k a v := by
  refine Descent.induction ?_ ?_ ?_
  · have := maps_def L
    apply Definable.all
    apply Definable.exs
    apply DefinableRel₄.comp (P := Maps L) <;> infer_instance
  · exact fun _ => ⟨0,tail_zero _,by simp⟩
  intro j ih a
  obtain ⟨v,hv⟩ := ih (π₁ a)
  exact ⟨_,hv.step⟩

def moved (L : Slots t b) (n k a : V) := Classical.epsilon (Maps L n k a)

theorem moved_maps (L : Slots t b) (n k a : V) : Maps L n k a (moved L n k a) :=
  Classical.epsilon_spec (maps_exist L k n a)

theorem Maps.eq (h : Maps L n k a v) : v = moved L n k a := by
  have u := moved_maps L n k a
  exact unique _ _ _ h.1 u.1 (fun i hi => (h.2 i hi).trans (u.2 i hi).symm)

theorem moved_def (L : Slots t b) : ℒₒᵣ-function₃ (moved L) := by
  have := maps_def L
  have ar : ℒₒᵣ-relation₄[V] (fun v n k a => Maps L n k a v) := by
    apply DefinableRel₄.comp (P := Maps L) <;> infer_instance
  exact ar.of_iff fun v => show v 0 = moved L (v 1) (v 2) (v 3) ↔ _ from
    ⟨fun h => h.symm ▸ moved_maps _ _ _ _,fun h => Maps.eq h⟩

theorem moved_next (L : Slots t b) (n k a : V) :
    moved L (n+1) k a = ⟪moved L n k (π₁ a),actOne L k (π₂ a)⟫ :=
  (Maps.eq (Maps.step (a := a) (moved_maps L n k (π₁ a)))).symm

theorem moved_item (L : Slots t b) (n m u x y a : V) (hi : i < n) :
    item (moved L n ⟪m,u,x,y⟫ a) i = L.send m u x y (item a i) :=
  ((moved_maps L n ⟪m,u,x,y⟫ a).2 i hi).trans (actOne_eq _ _ _ _ _ _)

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
