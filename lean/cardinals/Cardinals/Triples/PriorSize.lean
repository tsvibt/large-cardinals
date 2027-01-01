module

public import Cardinals.Triples.PriorModel

/-!
# One arithmetic bound for all shorter tuples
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
namespace Prior
open Records OnePair ArithmeticRecord SavedRecord Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax

variable {w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {L K : Slots t (point t B H)} {R : Comparison L}

theorem bound_all (h : Bounded L) (n : V) :
    ∃ R : V, ∀ m ≤ n, ∀ x ∈ carrier w, ∀ a, Accepts L m x a → a ≤ R := by
  obtain ⟨D,hd⟩ := h
  have ar : ℒₒᵣ-predicate[V] (fun k =>
      ∃ R, ∀ m ≤ k, ∀ x ∈ carrier w, ∀ a, Accepts L m x a → a ≤ R) := by
    have := accepts_def L
    apply Definable.exs
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel₃.comp (P := Accepts L) <;> infer_instance
    apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
  refine Descent.induction ar ?_ ?_ n
  · refine ⟨0,fun m hm _ _ a ha => ?_⟩
    have eq : m = 0 := le_antisymm hm zero_le
    subst m
    exact ((tail_zero a).symm.trans ha.1).le
  intro k ih
  obtain ⟨R,hR⟩ := ih
  refine ⟨⟪R,D⟫,fun m hm x hx a ha => ?_⟩
  rcases zero_or_succ m with rfl | ⟨j,rfl⟩
  · exact ((tail_zero a).symm.trans ha.1).le.trans zero_le
  have jk := lt_succ_iff_le.mp (lt_iff_succ_le.mpr hm)
  obtain ⟨hu,hv⟩ := (accepts_next _ _ _ _).mp ha
  have lt := pair_le_pair (hR j jk x hx _ hu) (hd ⟨x,hx⟩ _ hv)
  rwa [pair_unpair] at lt

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
