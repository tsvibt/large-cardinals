module

public import Cardinals.Triples.RawAtoms

/-!
# Numerical compiler input including all tabulated guard and atom tests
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

def tab (Q : V → V → V → V → Prop) (o k d : V) :=
  tabulate (Q o) (carrier (worldOf o)) (ht o) k d

theorem tab_def {Q : V → V → V → V → Prop} (ok : ℒₒᵣ-relation₄ Q) :
    ℒₒᵣ-function₃ (tab Q) := by
  have rel : ℒₒᵣ-relation₄[V] (fun v o k d =>
      ∀ j, j ∈ v ↔ j < ceilingAt (carrier (worldOf o)) (ht o) d ∧ Q o k (π₁ j) (π₂ j)) := by
    apply Definable.all
    apply Definable.biconditional
    · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := (· < ·))
      · infer_instance
      apply DefinableFunction₃.comp (F := ceilingAt)
      · apply DefinableFunction₁.comp (F := carrier)
        apply DefinableFunction₁.comp (F := worldOf); infer_instance
      · apply DefinableFunction₁.comp (F := ht); infer_instance
      infer_instance
    apply DefinableRel₄.comp (P := Q)
    · infer_instance
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  refine rel.of_iff fun v => ?_
  have ar : ℒₒᵣ-relation₃ (Q (v 1)) := by
    apply DefinableRel₄.comp (P := Q) <;> infer_instance
  change v 0 = tab Q (v 1) (v 2) (v 3) ↔ _
  unfold tab
  constructor
  · intro eq j
    rw [eq,tabulate_mem ar]
  exact fun f => mem_ext fun j => (f j).trans (tabulate_mem ar _ _ _ _ _).symm

variable (R : V → V → Prop) (ar : ℒₒᵣ-relation R)

def feed (o D T d z : V) :=
  (mux (π₁ z) 0 (frameAt T D (π₂ z)) (mux (π₁ z) 1 d (mux (π₁ z) 2 (tab every o (width D (π₂ z)) (frameAt T D (π₂ z))) (mux (π₁ z) 3 (tab testLast o (π₂ z) (frameAt T D ((π₂ z) + 1))) (mux (π₁ z) 4 (tab (atomic R) o (π₂ z) (frameAt T D (π₁ (π₂ z)))) (worldOf o))))))

include ar in
theorem feed_def : Language.DefinableFunction₅ ℒₒᵣ (feed R) := by
  have := tab_def (V := V) every_def
  have := tab_def (V := V) testLast_def
  have := tab_def (atomic_def R ar)
  unfold feed
  apply DefinableFunction₄.comp (F := mux)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := frameAt)
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · infer_instance
  · infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := tab every)
    · infer_instance
    · apply DefinableFunction₂.comp (F := width)
      · infer_instance
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₃.comp (F := frameAt)
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := tab testLast)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₃.comp (F := frameAt)
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := (· + ·))
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := tab (atomic R))
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₃.comp (F := frameAt)
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableFunction₁.comp (F := worldOf); infer_instance

variable (t : Valid false (graph (worldOf o)) (unit (worldOf o)) (carrier (worldOf o)))
  (hb : (point t (start o) (ht o)).val = base (worldOf o))

theorem feed_eq (hi : 5+1 ≤ ht o) (D T d : V) :
    let A := trial R ar t hb hi
    feed R o D T d = fields A.E (Tuples.answers (firstSigns A) A.other) D A.h T d := by
  funext z
  unfold feed tab
  rw [every_eq R ar t hb hi,guard_eq R ar t hb hi,atomic_eq R ar t hb hi]
  rfl

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
