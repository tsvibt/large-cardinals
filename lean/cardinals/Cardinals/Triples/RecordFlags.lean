module

public import Cardinals.Triples.RecordSource

/-!
# Writing exactly the two storage bits

The operation overwrites tags zero and one, preserving all higher
tags. Its graph is arithmetic on the time and the header.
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
namespace Records
open OnePair
variable {w B H h k x y p u v a z S U f r : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w} {d : LabelsPA.Filter V}
namespace Plan
variable (M : Plan t k B H hb d h)

def store (P : RankTest M.dom r) (x p : V) := rawBit P k (M.head.spine p) x p

theorem store_def (P : RankTest M.dom r) : ℒₒᵣ-relation (M.store P) := by
  have := rawBit_arith P k
  have := M.head.arith
  unfold store
  apply DefinableRel₃.comp (P := rawBit P k)
  · apply DefinableFunction₁.comp (F := M.head.spine); infer_instance
  all_goals infer_instance

def one := M.store (doubleRead M.guard M.pos M.neg)
def two := M.store (doubleReject M.guard M.pos M.neg).K

def entry (x p i : V) :=
  (i = ⟪(0 : V),(0 : V)⟫ ∧ M.one x p) ∨ (i = ⟪(1 : V),(0 : V)⟫ ∧ M.two x p) ∨
    (2 ≤ π₁ i ∧ i ∈ π₂ (M.src.view x p))

theorem entry_def : ℒₒᵣ-relation₃ M.entry := by
  have := M.src.view_def
  have d1 : ℒₒᵣ-relation M.one := M.store_def _
  have d2 : ℒₒᵣ-relation M.two := M.store_def _
  unfold entry
  apply Definable.or
  · apply Definable.and
    · apply DefinableRel.comp (P := Eq)
      · infer_instance
      apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    apply DefinableRel.comp (P := M.one) <;> infer_instance
  apply Definable.or
  · apply Definable.and
    · apply DefinableRel.comp (P := Eq)
      · infer_instance
      apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    apply DefinableRel.comp (P := M.two) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := (· ≤ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply DefinableRel.comp (P := (· ∈ ·))
  · infer_instance
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₂.comp (F := M.src.view) <;> infer_instance

def write (x p : V) := Classical.epsilon (fun o : V => ∀ i, i ∈ o ↔ M.entry x p i)

theorem written (x p i : V) : i ∈ M.write x p ↔ M.entry x p i := by
  have := M.entry_def
  have ar : ℒₒᵣ-predicate (M.entry x p) := by
    apply DefinableRel₃.comp (P := M.entry) <;> infer_instance
  let dataSet := π₂ (M.src.view x p)
  let flags : V := {⟪(0 : V),(0 : V)⟫,⟪(1 : V),(0 : V)⟫}
  have bounded (j : V) (u : M.entry x p j) : j < dataSet + flags := by
    rcases u with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨_,m⟩
    · rw [add_comm]
      exact (lt_of_mem (show ⟪(0 : V),(0 : V)⟫ ∈ flags by simp [flags])).trans_le le_self_add
    · rw [add_comm]
      exact (lt_of_mem (show ⟪(1 : V),(0 : V)⟫ ∈ flags by simp [flags])).trans_le le_self_add
    exact (lt_of_mem m).trans_le le_self_add
  obtain ⟨o,ho⟩ := finite_part ar (dataSet + flags)
  have ex : ∃ q : V, ∀ j, j ∈ q ↔ M.entry x p j :=
    ⟨o,fun j => (ho j).trans ⟨And.right,fun v => ⟨bounded j v,v⟩⟩⟩
  exact Classical.epsilon_spec ex i

theorem write_def : ℒₒᵣ-function₂ M.write := by
  have := M.entry_def
  have ar : ℒₒᵣ-relation₃[V] (fun o x p => ∀ i, i ∈ o ↔ M.entry x p i) := by
    apply Definable.all
    apply Definable.biconditional
    · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
    apply DefinableRel₃.comp (P := M.entry) <;> infer_instance
  refine ar.of_iff fun v => ?_
  change v 0 = M.write (v 1) (v 2) ↔ _
  constructor
  · intro eq i
    rw [eq,M.written]
  exact fun h => mem_ext fun i => (h i).trans (M.written _ _ _).symm

end Plan
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
