module

public import Cardinals.Triples.SyntaxPrimitive

/-!
# Uniform finite parts of a family of rank tests

The key and frame can both vary in the model. The finite part at
the largest allowed rank works for every requested padding.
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

def ceilingAt (s h d : V) := ⟪under (⟪h,s⟫+1),π₁ d⟫+1

instance ceilingAt_def : ℒₒᵣ-function₃[V] ceilingAt := by
  unfold ceilingAt
  apply DefinableFunction₂.comp (F := (· + ·))
  · apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₁.comp (F := under)
      apply DefinableFunction₂.comp (F := (· + ·))
      · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
      infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  infer_instance

def tabulate (R : V → V → V → Prop) (s h k d : V) :=
  Classical.epsilon (fun v : V => ∀ j, j ∈ v ↔ j < ceilingAt s h d ∧ R k (π₁ j) (π₂ j))

variable {R : V → V → V → Prop} {h : V}

theorem tabulate_mem (ar : ℒₒᵣ-relation₃ R) (s h k d j : V) :
    j ∈ tabulate R s h k d ↔ j < ceilingAt s h d ∧ R k (π₁ j) (π₂ j) := by
  have pred : ℒₒᵣ-predicate[V] (fun j => R k (π₁ j) (π₂ j)) := by
    apply DefinableRel₃.comp (P := R)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  exact Classical.epsilon_spec (finite_part pred (ceilingAt s h d)) j

theorem tabulate_def (ar : ℒₒᵣ-relation₃ R) (s h : V) :
    ℒₒᵣ-function₂ (tabulate R s h) := by
  have rel : ℒₒᵣ-relation₃[V] (fun v k d =>
      ∀ j, j ∈ v ↔ j < ceilingAt s h d ∧ R k (π₁ j) (π₂ j)) := by
    apply Definable.all
    apply Definable.biconditional
    · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := (· < ·))
      · infer_instance
      apply DefinableFunction₃.comp (F := ceilingAt) <;> infer_instance
    apply DefinableRel₃.comp (P := R)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  refine rel.of_iff fun v => ?_
  change v 0 = tabulate R s h (v 1) (v 2) ↔ _
  constructor
  · intro eq j
    rw [eq,tabulate_mem ar]
  exact fun f => mem_ext fun j => (f j).trans (tabulate_mem ar _ _ _ _ _).symm

theorem uniform (ar : ℒₒᵣ-relation₃ R) (A : RankTest L r) (fr : Frame L d)
    (eq : ∀ S a, R k S a ↔ A.holds S a) :
    Syntax.UniformData A h (tabulate R (carrier w) h k d) := by
  intro j jh _ S u clean _ hu
  have grow : under (⟪j,carrier w⟫+1) ≤ under (⟪h,carrier w⟫+1) := by
    apply below_bound
    exact fun _ hx => (lt_succ_iff_le.mp (mem_under_iff.mp hx)).trans (pair_le_pair jh le_rfl)
  rw [tabulate_mem ar,pi₁_pair,pi₂_pair,eq]
  exact and_iff_right (lt_succ_iff_le.mpr (pair_le_pair ((clean_le clean).trans grow)
    (lt_of_mem_rng ((fr.valid _ _).mpr hu)).le))

theorem present (ar : ℒₒᵣ-relation₃ R) (A : RankTest L h) (fr : Frame L d)
    (eq : ∀ S a, R k S a ↔ A.holds S a) :
    Syntax.Data A (tabulate R (carrier w) h k d) :=
  uniform (h := h) ar A fr eq h le_rfl le_rfl

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
