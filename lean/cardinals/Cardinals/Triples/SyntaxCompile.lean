module

public import Cardinals.Triples.SyntaxBlocks
public import Cardinals.Triples.SignWitness

/-!
# A uniform arithmetic compiler, including nonstandard cutoffs

Hu's MatrixProduce bounds addresses before growing a table. Here the
cutoff itself bounds both axes. Internal array choice fills every
instruction in one pass and the earlier matrix evaluator supplies
the recursive semantics.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Syntax
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 2200000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Signs

variable {b p c z n k : V}

def Rows (b p : V) :=
  world p = trial b ∧ len p = size b ∧
    ∀ z ≤ limit b, ∀ n ≤ limit b, ∀ k < 16,
      row p (here b z n k) = instruction b z n k

instance rows_def : ℒₒᵣ-relation[V] Rows := by
  unfold Rows
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := world); infer_instance
    apply DefinableFunction₁.comp (F := trial); infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := len); infer_instance
    apply DefinableFunction₁.comp (F := size); infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ≤ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := limit); infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ≤ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := limit); infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₂.comp (F := row)
    · infer_instance
    apply DefinableFunction₄.comp (F := here) <;> infer_instance
  apply DefinableFunction₄.comp (F := instruction) <;> infer_instance

theorem rows_exist (b : V) : ∃ p, Rows b p := by
  have ar : ℒₒᵣ-relation[V] (fun i v =>
      ∀ z ≤ limit b, ∀ n ≤ limit b, ∀ k < 16,
        i = here b z n k → v = instruction b z n k) := by
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·))
      · infer_instance
      apply DefinableFunction₁.comp (F := limit); infer_instance
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·))
      · infer_instance
      apply DefinableFunction₁.comp (F := limit); infer_instance
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel.comp (P := Eq)
      · infer_instance
      apply DefinableFunction₄.comp (F := here) <;> infer_instance
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₄.comp (F := instruction) <;> infer_instance
  obtain ⟨D,hD⟩ := array_choice (n := size b) ar (by
    intro i _
    by_cases used : ∃ z ≤ limit b, ∃ n ≤ limit b, ∃ k < 16, i = here b z n k
    · obtain ⟨z,_,n,hn,k,hk,rfl⟩ := used
      refine ⟨instruction b z n k,fun x _ m hm j hj eq => ?_⟩
      obtain ⟨same,rfl,rfl⟩ := unique hn hm hk hj eq
      have := add_right_cancel same
      rw [this]
    exact ⟨0,fun z hz n hn k hk eq => (used ⟨z,hz,n,hn,k,hk,eq⟩).elim⟩)
  refine ⟨⟪trial b,size b,D⟫,by simp [world],by simp [len],?_⟩
  intro z hz n hn k hk
  simp only [row,pi₂_pair]
  exact hD _ (inside hz hn hk) z hz n hn k hk rfl

def compile (b : V) := Classical.epsilon (Least (Rows b))

theorem least_compile (b : V) : Least (Rows b) (compile b) := by
  apply Classical.epsilon_spec
  apply least_arith _ (rows_exist b)
  apply DefinableRel.comp (P := Rows) <;> infer_instance

theorem compiled (b : V) : Rows b (compile b) := (least_compile b).1

instance compile_def : ℒₒᵣ-function₁[V] compile := by
  have graph : ℒₒᵣ-relation[V] (fun p b => Least (Rows b) p) := by
    unfold Least
    definability
  exact graph.of_iff fun v => show v 0 = compile (v 1) ↔ _ from
    ⟨fun eq => eq.symm ▸ least_compile _,fun h => h.unique (least_compile _)⟩

theorem Rows.atRow (h : Rows b p) (hz : z ≤ limit b) (hn : n ≤ limit b) (hk : k < 16) :
    here b z n k < len p ∧ row p (here b z n k) = instruction b z n k :=
  ⟨by rw [h.2.1]; exact inside hz hn hk,h.2.2 z hz n hn k hk⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Syntax
end
