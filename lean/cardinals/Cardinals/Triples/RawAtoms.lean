module

public import Cardinals.Triples.RawFrames

/-!
# Arithmetic input tables for the compiler with the world variable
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

def zeroLabel (o S z : V) :=
  ((member o (GroundCode.entry o S 0) z) ∧ (((π₁ z) = (base (worldOf o))) ∧ ((LabelsPA.fieldAt z 5) = 0)))

instance zeroLabel_def : ℒₒᵣ-relation₃[V] zeroLabel := by
  unfold zeroLabel
  apply Definable.and
  · apply DefinableRel₃.comp (P := member)
    · infer_instance
    · apply DefinableFunction₃.comp (F := GroundCode.entry) <;> infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := base)
    apply DefinableFunction₁.comp (F := worldOf); infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₂.comp (F := LabelsPA.fieldAt) <;> infer_instance
  infer_instance

def prePos (o S a : V) :=
  ((((π₁ (π₂ a)) = (base (worldOf o))) ∧ (Cell.smaller (worldOf o) a)) ∨ ((¬((π₁ (π₂ a)) = (base (worldOf
    o)))) ∧ (∃ z, ((zeroLabel o S z) ∧ (observed o 2 S (Cell.atZero a z))))))

instance prePos_def : ℒₒᵣ-relation₃[V] prePos := by
  unfold prePos
  apply Definable.or
  · apply Definable.and
    · apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₁.comp (F := pi₁)
        apply DefinableFunction₁.comp (F := pi₂); infer_instance
      apply DefinableFunction₁.comp (F := base)
      apply DefinableFunction₁.comp (F := worldOf); infer_instance
    apply DefinableRel.comp (P := Cell.smaller)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    infer_instance
  apply Definable.and
  · apply Definable.not
    apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₁.comp (F := base)
    apply DefinableFunction₁.comp (F := worldOf); infer_instance
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel₃.comp (P := zeroLabel) <;> infer_instance
  apply DefinableRel₄.comp (P := observed)
  · infer_instance
  · infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := Cell.atZero) <;> infer_instance

def preNeg (o S a : V) :=
  ((((π₁ (π₂ a)) = (base (worldOf o))) ∧ (¬(Cell.smaller (worldOf o) a))) ∨ ((¬((π₁ (π₂ a)) = (base
    (worldOf o)))) ∧ (∃ z, ((zeroLabel o S z) ∧ (observed o 3 S (Cell.atZero a z))))))

instance preNeg_def : ℒₒᵣ-relation₃[V] preNeg := by
  unfold preNeg
  apply Definable.or
  · apply Definable.and
    · apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₁.comp (F := pi₁)
        apply DefinableFunction₁.comp (F := pi₂); infer_instance
      apply DefinableFunction₁.comp (F := base)
      apply DefinableFunction₁.comp (F := worldOf); infer_instance
    apply Definable.not
    apply DefinableRel.comp (P := Cell.smaller)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    infer_instance
  apply Definable.and
  · apply Definable.not
    apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₁.comp (F := base)
    apply DefinableFunction₁.comp (F := worldOf); infer_instance
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel₃.comp (P := zeroLabel) <;> infer_instance
  apply DefinableRel₄.comp (P := observed)
  · infer_instance
  · infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := Cell.atZero) <;> infer_instance

def every (o n S a : V) :=
  (∀ i, ((i < n) → (guarded o S (item a i))))

instance every_def : ℒₒᵣ-relation₄[V] every := by
  unfold every
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply DefinableRel₃.comp (P := guarded)
  · infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := item) <;> infer_instance

def testLast (o _k S a : V) :=
  (guarded o S (π₂ a))

instance testLast_def : ℒₒᵣ-relation₄[V] testLast := by
  unfold testLast
  apply DefinableRel₃.comp (P := guarded)
  · infer_instance
  · infer_instance
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

variable (R : V → V → Prop) (ar : ℒₒᵣ-relation R)

def numAtom (o a : V) :=
  Cell.arithmetic (worldOf o) R a ∨
  (Forward R ∧ Window.inside (worldOf o) (π₁ a) (π₂ a))

include ar in
theorem numAtom_def : ℒₒᵣ-relation[V] (numAtom R) := by
  have pure : ℒₒᵣ-relation[V] (fun o a => Cell.arithmetic (worldOf o) R a) := by
    unfold Cell.arithmetic
    apply Definable.and
    · apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₁.comp (F := pi₁)
        apply DefinableFunction₁.comp (F := pi₁); infer_instance
      apply DefinableFunction₁.comp (F := base)
      apply DefinableFunction₁.comp (F := worldOf); infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₁.comp (F := pi₁)
        apply DefinableFunction₁.comp (F := pi₂); infer_instance
      apply DefinableFunction₁.comp (F := base)
      apply DefinableFunction₁.comp (F := worldOf); infer_instance
    apply DefinableRel.comp (P := R)
    · apply DefinableFunction₂.comp (F := LabelsPA.fieldAt)
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      infer_instance
    apply DefinableFunction₂.comp (F := LabelsPA.fieldAt)
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    infer_instance
  unfold numAtom Forward
  apply Definable.or
  · exact pure
  apply Definable.and
  · apply Definable.exs
    apply Definable.exs
    apply Definable.and
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    apply DefinableRel.comp (P := R) <;> infer_instance
  apply DefinableRel₃.comp (P := Window.inside)
  · apply DefinableFunction₁.comp (F := worldOf); infer_instance
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

def pick (o i j S a : V) :=
  (((i = 0) ∧ (((j = 0) ∧ (numAtom R o a)) ∨ ((j = 1) ∧ (¬(numAtom R o a))))) ∨ ((i = 1) ∧ (((j = 0) ∧
    (prePos o S a)) ∨ ((j = 1) ∧ (preNeg o S a)))))

include ar in
theorem pick_def : ℒₒᵣ-relation₅[V] (pick R) := by
  have := numAtom_def R ar
  unfold pick
  apply Definable.or
  · apply Definable.and
    · apply DefinableRel.comp (P := Eq) <;> infer_instance
    apply Definable.or
    · apply Definable.and
      · apply DefinableRel.comp (P := Eq) <;> infer_instance
      apply DefinableRel.comp (P := numAtom R) <;> infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := Eq) <;> infer_instance
    apply Definable.not
    apply DefinableRel.comp (P := numAtom R) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq) <;> infer_instance
  apply Definable.or
  · apply Definable.and
    · apply DefinableRel.comp (P := Eq) <;> infer_instance
    apply DefinableRel₃.comp (P := prePos) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq) <;> infer_instance
  apply DefinableRel₃.comp (P := preNeg) <;> infer_instance

def atomic (o u S a : V) :=
  (pick R o (π₁ (π₂ (π₁ (π₂ u)))) (π₂ (π₂ u)) S (argsAt (π₁ u) (π₂ (π₂ (π₁ (π₂ u)))) a))

include ar in
theorem atomic_def : ℒₒᵣ-relation₄[V] (atomic R) := by
  have := pick_def R ar
  unfold atomic
  apply DefinableRel₅.comp (P := pick R)
  · infer_instance
  · apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  · apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  · infer_instance
  apply DefinableFunction₃.comp (F := argsAt)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  infer_instance

variable (t : Valid false (graph (worldOf o)) (unit (worldOf o)) (carrier (worldOf o)))
  (hb : (point t (start o) (ht o)).val = base (worldOf o))

def trial (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (t : Valid false (graph (worldOf o)) (unit (worldOf o)) (carrier (worldOf o)))
    (hb : (point t (start o) (ht o)).val = base (worldOf o))
    (hi : 5+1 ≤ ht o) : Trial V :=
  ⟨worldOf o,t,start o,ht o,hb,ht o,hi,R,ar⟩

variable (hi : 5+1 ≤ ht o)

theorem every_eq : every o = Every (trial R ar t hb hi).E := by
  funext n S a
  exact propext (forall_congr' fun i => forall_congr' fun _ => guard_iff t hb (plain V) S (item a i))

theorem guard_eq : testLast o = guardTest (trial R ar t hb hi).E := by
  funext k S a
  exact propext (guard_iff t hb (plain V) S (π₂ a))

theorem atomic_eq : atomic R o = Tuples.answers (firstSigns (trial R ar t hb hi)) (trial R ar t hb hi).other := by
  funext u S a
  apply propext
  simp only [atomic,pick,numAtom,prePos,preNeg,zeroLabel,observed_eq t,member_iff t hb,GroundCode.entry_eq t]
  unfold firstSigns
  by_cases rich : Forward R
  · rw [ite_eq_left (show Forward (trial R ar t hb hi).rel from rich)]
    simp only [rich,true_and]
    rfl
  rw [ite_eq_right (show ¬Forward (trial R ar t hb hi).rel from rich)]
  simp only [rich,false_and,or_false]
  rfl

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
