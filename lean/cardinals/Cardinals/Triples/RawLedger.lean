module

public import Cardinals.Triples.RawDurable

/-!
# Arithmetic recognition of the retained ledger and name arrays
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

def kept (D : V) (o b p T E : V) :=
  (((accept o (width D (π₂ p)) (GroundCode.entry o T 0) (π₁ E)) ∧ (every o (width D (π₂ p)) T (π₁ E))) ∧
    ((eligible o T (π₂ E)) ∧ (durableTest D o b p T E)))

instance kept_def (D : V) : ℒₒᵣ-relation₅[V] (kept D) := by
  unfold kept
  apply Definable.and
  · apply Definable.and
    · apply DefinableRel₄.comp (P := accept)
      · infer_instance
      · apply DefinableFunction₂.comp (F := width)
        · infer_instance
        apply DefinableFunction₁.comp (F := pi₂); infer_instance
      · apply DefinableFunction₃.comp (F := GroundCode.entry) <;> infer_instance
      apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableRel₄.comp (P := every)
    · infer_instance
    · apply DefinableFunction₂.comp (F := width)
      · infer_instance
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := eligible)
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableRel₅.comp (P := durableTest D) <;> infer_instance

def keptList (D m : V) (o b T G E : V) :=
  (∀ i, ((i < m) → (kept D o b ⟪(π₁ (zget G i)),(π₁ (π₂ (zget G i)))⟫ T (zget E i))))

instance keptList_def (D m : V) : ℒₒᵣ-relation₅[V] (keptList D m) := by
  unfold keptList
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply DefinableRel₅.comp (P := kept D)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := zget) <;> infer_instance

def earlier (o m T E : V) :=
  (∀ i, ((i < m) → (¬(leq (worldOf o) (GroundCode.entry o T 0) (π₁ (π₂ (zget E i)))))))

instance earlier_def : ℒₒᵣ-relation₄[V] earlier := by
  unfold earlier
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply Definable.not
  apply DefinableRel₃.comp (P := leq)
  · apply DefinableFunction₁.comp (F := worldOf); infer_instance
  · apply DefinableFunction₃.comp (F := GroundCode.entry) <;> infer_instance
  apply DefinableFunction₁.comp (F := pi₁)
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₂.comp (F := zget) <;> infer_instance

def named (o s T I : V) :=
  (∀ i, ((i < s) → (eligible o T (zget I i))))

instance named_def : ℒₒᵣ-relation₄[V] named := by
  unfold named
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply DefinableRel₃.comp (P := eligible)
  · infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := zget) <;> infer_instance

variable (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
variable (t : Valid false (graph (worldOf o)) (unit (worldOf o)) (carrier (worldOf o)))
  (hb : (point t (start o) (ht o)).val = base (worldOf o))
variable (hi : 5+1 ≤ ht o)
local notation "M" => trial R ar t hb hi

theorem kept_iff (D b c n T q a : V) :
    kept D o b ⟪c,n⟫ T ⟪q,a⟫ ↔ Kept M D b c n T q a := by
  simp only [kept,pi₁_pair,pi₂_pair,accept_iff t hb,GroundCode.entry_eq t,
    every_eq R ar t hb hi,eligible_iff R ar t hb hi,durable_iff R ar t hb hi]
  rfl

theorem list_iff (D m b T G E : V) :
    keptList D m o b T G E ↔ Ledger M D b G m T E := by
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  have hx := kept_iff R ar t hb hi D b (formulaOf G i) (depthOf G i) T
    (tupleOf E i) (labelOf E i)
  rw [show ⟪tupleOf E i,labelOf E i⟫ = zget E i from pair_unpair _] at hx
  exact hx

theorem earlier_iff (m T E : V) : earlier o m T E ↔ TopsBelow M m T E := by
  simp only [earlier,GroundCode.entry_eq t]
  rfl

theorem named_iff (s T I : V) : named o s T I ↔ Names M s T I := by
  simp only [named,eligible_iff R ar t hb hi]
  rfl

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
