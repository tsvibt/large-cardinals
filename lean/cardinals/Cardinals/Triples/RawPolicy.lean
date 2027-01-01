module

public import Cardinals.Triples.RawAgreement

/-!
# The complete label admission policy on numerical trial codes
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

def shaped (o x a : V) :=
  ((Sole a 6 (Cell.spine a)) ∧ ((GroundCode.column o 5 (Cell.spine a)) ∧ ((Sole a 5 (GroundCode.entry o
    (Cell.spine a) 0)) ∧ ((level (worldOf o) (π₁ a) (GroundCode.entry o (Cell.spine a) 5)) ∧ ((leq
    (worldOf o) (boundary a) (GroundCode.entry o (Cell.spine a) 0)) ∧ (∀ f, (∀ y, ((Live (worldOf o) f x
    y) → (∀ i, ((i ≤ 5) → (level (worldOf o) (zget f (GroundCode.entry o (Cell.spine a) i))
    (GroundCode.entry o (Cell.spine (jump (worldOf o) f x y a)) i))))))))))))

instance shaped_def : ℒₒᵣ-relation₃[V] shaped := by
  unfold shaped
  apply Definable.and
  · apply DefinableRel₃.comp (P := Sole)
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := Cell.spine); infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := GroundCode.column)
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := Cell.spine); infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := Sole)
    · infer_instance
    · infer_instance
    apply DefinableFunction₃.comp (F := GroundCode.entry)
    · infer_instance
    · apply DefinableFunction₁.comp (F := Cell.spine); infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := level)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₃.comp (F := GroundCode.entry)
    · infer_instance
    · apply DefinableFunction₁.comp (F := Cell.spine); infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := leq)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · apply DefinableFunction₁.comp (F := boundary); infer_instance
    apply DefinableFunction₃.comp (F := GroundCode.entry)
    · infer_instance
    · apply DefinableFunction₁.comp (F := Cell.spine); infer_instance
    infer_instance
  apply Definable.all
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₄.comp (P := Live)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · infer_instance
    · infer_instance
    infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
  apply DefinableRel₃.comp (P := level)
  · apply DefinableFunction₁.comp (F := worldOf); infer_instance
  · apply DefinableFunction₂.comp (F := zget)
    · infer_instance
    apply DefinableFunction₃.comp (F := GroundCode.entry)
    · infer_instance
    · apply DefinableFunction₁.comp (F := Cell.spine); infer_instance
    infer_instance
  apply DefinableFunction₃.comp (F := GroundCode.entry)
  · infer_instance
  · apply DefinableFunction₁.comp (F := Cell.spine)
    apply DefinableFunction₅.comp (F := jump)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · infer_instance
    · infer_instance
    · infer_instance
    infer_instance
  infer_instance

def good (o S a : V) :=
  ((liveCol o S) → ((GroundCode.column o (ht o) S) → ((guarded o S (π₁ a)) → ((guarded o S (π₁ (π₂ a))) →
    ((guarded o S (π₂ (π₂ a))) → ((∀ U, ((GroundCode.chain o (ht o) (0 + 1) S U) → (¬((observed o 2 S a) ∧
    (observed o 3 S a))))) ∧ (¬((reject o 2 S a) ∧ (reject o 3 S a)))))))))

instance good_def : ℒₒᵣ-relation₃[V] good := by
  unfold good
  apply Definable.imp
  · apply DefinableRel.comp (P := liveCol) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel₃.comp (P := GroundCode.column)
    · infer_instance
    · apply DefinableFunction₁.comp (F := ht); infer_instance
    infer_instance
  apply Definable.imp
  · apply DefinableRel₃.comp (P := guarded)
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply Definable.imp
  · apply DefinableRel₃.comp (P := guarded)
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply Definable.imp
  · apply DefinableRel₃.comp (P := guarded)
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply Definable.and
  · apply Definable.all
    apply Definable.imp
    · apply DefinableRel₅.comp (P := GroundCode.chain)
      · infer_instance
      · apply DefinableFunction₁.comp (F := ht); infer_instance
      · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
      · infer_instance
      infer_instance
    apply Definable.not
    apply Definable.and
    · apply DefinableRel₄.comp (P := observed) <;> infer_instance
    apply DefinableRel₄.comp (P := observed) <;> infer_instance
  apply Definable.not
  apply Definable.and
  · apply DefinableRel₄.comp (P := reject) <;> infer_instance
  apply DefinableRel₄.comp (P := reject) <;> infer_instance

def screen (o s x a : V) :=
  (∀ u, ((⟪x,u⟫ ∈ s) → (∀ v, ((⟪x,v⟫ ∈ s) → ((¬(Outside (worldOf o) a ⟪u,v⟫)) → (∀ S, (((GroundCode.entry o S 0) = x) → (good o S ⟪a,⟪u,v⟫⟫))))))))

instance screen_def : ℒₒᵣ-relation₄[V] screen := by
  unfold screen
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    infer_instance
  apply Definable.imp
  · apply Definable.not
    apply DefinableRel₃.comp (P := Outside)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₃.comp (F := GroundCode.entry) <;> infer_instance
    infer_instance
  apply DefinableRel₃.comp (P := good)
  · infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair) <;> infer_instance

def numberTest (o x a : V) :=
  (((π₁ a) = (base (worldOf o))) → ((∃ n, ((presentAt o x n) ∧ ((data a) = (Ground.numeral (worldOf o)
    n)))) ∧ (∀ f, (∀ y, ((Live (worldOf o) f x y) → ((LabelsPA.present (jump (worldOf o) f x y a)) =
    (LabelsPA.present a)))))))

instance numberTest_def : ℒₒᵣ-relation₃[V] numberTest := by
  unfold numberTest
  apply Definable.imp
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := base)
    apply DefinableFunction₁.comp (F := worldOf); infer_instance
  apply Definable.and
  · apply Definable.exs
    apply Definable.and
    · apply DefinableRel₃.comp (P := presentAt) <;> infer_instance
    apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := data); infer_instance
    apply DefinableFunction₂.comp (F := Ground.numeral)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    infer_instance
  apply Definable.all
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₄.comp (P := Live)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · infer_instance
    · infer_instance
    infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₁.comp (F := LabelsPA.present)
    apply DefinableFunction₅.comp (F := jump)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · infer_instance
    · infer_instance
    · infer_instance
    infer_instance
  apply DefinableFunction₁.comp (F := LabelsPA.present); infer_instance

def policy (o s x a : V) :=
  ((LabelsPA.Stable (worldOf o) x a) ∧ ((LabelsPA.Coherent (worldOf o) x a) ∧ ((LabelsPA.Upward (worldOf
    o) s x a) ∧ ((LabelsPA.Old (worldOf o) s x a) ∧ ((numberTest o x a) ∧ ((¬((π₁ a) = (base (worldOf
    o)))) → ((leq (worldOf o) (base (worldOf o)) (π₁ a)) ∧ ((screen o s x a) ∧ ((shaped o x a) ∧ ((¬(leq
    (worldOf o) (π₁ a) (base (worldOf o)))) ∧ ((worldOf o) = (worldOf o))))))))))))

instance policy_def : ℒₒᵣ-relation₄[V] policy := by
  unfold policy
  apply Definable.and
  · apply DefinableRel₃.comp (P := LabelsPA.Stable)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := LabelsPA.Coherent)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel₄.comp (P := LabelsPA.Upward)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · infer_instance
    · infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel₄.comp (P := LabelsPA.Old)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · infer_instance
    · infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := numberTest) <;> infer_instance
  apply Definable.imp
  · apply Definable.not
    apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := base)
    apply DefinableFunction₁.comp (F := worldOf); infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := leq)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · apply DefinableFunction₁.comp (F := base)
      apply DefinableFunction₁.comp (F := worldOf); infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply Definable.and
  · apply DefinableRel₄.comp (P := screen) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := shaped) <;> infer_instance
  apply Definable.and
  · apply Definable.not
    apply DefinableRel₃.comp (P := leq)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := base)
    apply DefinableFunction₁.comp (F := worldOf); infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₁.comp (F := worldOf); infer_instance
  apply DefinableFunction₁.comp (F := worldOf); infer_instance


end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
