module

public import Cardinals.Triples.RawFrames

/-!
# The arithmetic law for saved readings, including the two future paths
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

def eligible (o T a : V) :=
  ((member o (GroundCode.entry o T 0) a) ∧ (guarded o T a))

instance eligible_def : ℒₒᵣ-relation₃[V] eligible := by
  unfold eligible
  apply Definable.and
  · apply DefinableRel₃.comp (P := member)
    · infer_instance
    · apply DefinableFunction₃.comp (F := GroundCode.entry) <;> infer_instance
    infer_instance
  apply DefinableRel₃.comp (P := guarded) <;> infer_instance

def pass (o T W a : V) :=
  (send o (code (worldOf o) 0 0) T W a)

instance pass_def : ℒₒᵣ-function₄[V] pass := by
  unfold pass
  apply DefinableFunction₅.comp (F := send)
  · infer_instance
  · apply DefinableFunction₃.comp (F := code)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · infer_instance
    infer_instance
  · infer_instance
  · infer_instance
  infer_instance

def afterPair (o T W a z : V) :=
  ⟪(pass o T W a),⟪(pass o T W (π₁ z)),(pass o T W (π₂ z))⟫⟫

instance afterPair_def : Language.DefinableFunction₅ ℒₒᵣ (afterPair (V := V)) := by
  unfold afterPair
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₄.comp (F := pass) <;> infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₄.comp (F := pass)
    · infer_instance
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply DefinableFunction₄.comp (F := pass)
  · infer_instance
  · infer_instance
  · infer_instance
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

def flagAt (b j p X z : V) :=
  (bitAt b j ⟪(π₁ p),⟪(((π₂ p) + 1) + 1),⟪(π₁ X),(appendPair ⟪(π₂ X),z⟫)⟫⟫⟫)

instance flagAt_def : ℒₒᵣ-relation₅[V] flagAt := by
  have := append_def (V := V)
  unfold flagAt
  apply DefinableRel₃.comp (P := bitAt)
  · infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₂.comp (F := (· + ·))
    · apply DefinableFunction₂.comp (F := (· + ·))
      · apply DefinableFunction₁.comp (F := pi₂); infer_instance
      infer_instance
    infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply DefinableFunction₁.comp (F := appendPair)
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₁.comp (F := pi₂); infer_instance
  infer_instance

/-- p stores the formula and parameter depth, U the two columns,
and E the saved parameter tuple and label. -/
def reading (o b p U E : V) :=
  ((member o (GroundCode.entry o (π₁ U) 0) (π₂ E)) ∧ ((guarded o (π₁ U) (π₂ E)) ∧ ((¬(leq (worldOf o) (π₁
    (π₂ E)) (base (worldOf o)))) ∧ ((¬(leq (worldOf o) (boundary (π₂ E)) (base (worldOf o)))) ∧ ((member o
    (GroundCode.entry o (π₂ U) 0) (pass o (π₁ U) (π₂ U) (π₂ E))) ∧ ((guarded o (π₂ U) (pass o (π₁ U) (π₂
    U) (π₂ E))) ∧ (∀ z, (((member o (GroundCode.entry o (π₁ U) 0) (π₁ z)) ∧ (member o (GroundCode.entry o
    (π₁ U) 0) (π₂ z))) → ((guarded o (π₁ U) (π₁ z)) → ((guarded o (π₁ U) (π₂ z)) → ((¬(Outside (worldOf o)
    (π₂ E) z)) → (((flagAt b 11 p ⟪(π₁ U),(π₁ E)⟫ z) → (¬(reject o 2 (π₁ U) ⟪(π₂ E),z⟫))) ∧ (((flagAt b 12
    p ⟪(π₁ U),(π₁ E)⟫ z) → (¬(observed o 2 (π₁ U) ⟪(π₂ E),z⟫))) ∧ (((flagAt b 11 p ⟪(π₁ U),(π₁ E)⟫ z) →
    ((observed o 2 (π₂ U) (afterPair o (π₁ U) (π₂ U) (π₂ E) z)) ∧ (¬(observed o 3 (π₂ U) (afterPair o (π₁
    U) (π₂ U) (π₂ E) z))))) ∧ ((flagAt b 12 p ⟪(π₁ U),(π₁ E)⟫ z) → ((observed o 3 (π₂ U) (afterPair o (π₁
    U) (π₂ U) (π₂ E) z)) ∧ (¬(observed o 2 (π₂ U) (afterPair o (π₁ U) (π₂ U) (π₂ E) z)))))))))))))))))))

instance reading_def : ℒₒᵣ-relation₅[V] reading := by
  unfold reading
  apply Definable.and
  · apply DefinableRel₃.comp (P := member)
    · infer_instance
    · apply DefinableFunction₃.comp (F := GroundCode.entry)
      · infer_instance
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := guarded)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply Definable.and
  · apply Definable.not
    apply DefinableRel₃.comp (P := leq)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₁.comp (F := base)
    apply DefinableFunction₁.comp (F := worldOf); infer_instance
  apply Definable.and
  · apply Definable.not
    apply DefinableRel₃.comp (P := leq)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · apply DefinableFunction₁.comp (F := boundary)
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₁.comp (F := base)
    apply DefinableFunction₁.comp (F := worldOf); infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := member)
    · infer_instance
    · apply DefinableFunction₃.comp (F := GroundCode.entry)
      · infer_instance
      · apply DefinableFunction₁.comp (F := pi₂); infer_instance
      infer_instance
    apply DefinableFunction₄.comp (F := pass)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := guarded)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₄.comp (F := pass)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply Definable.all
  apply Definable.imp
  · apply Definable.and
    · apply DefinableRel₃.comp (P := member)
      · infer_instance
      · apply DefinableFunction₃.comp (F := GroundCode.entry)
        · infer_instance
        · apply DefinableFunction₁.comp (F := pi₁); infer_instance
        infer_instance
      apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableRel₃.comp (P := member)
    · infer_instance
    · apply DefinableFunction₃.comp (F := GroundCode.entry)
      · infer_instance
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply Definable.imp
  · apply DefinableRel₃.comp (P := guarded)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply Definable.imp
  · apply DefinableRel₃.comp (P := guarded)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply Definable.imp
  · apply Definable.not
    apply DefinableRel₃.comp (P := Outside)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    infer_instance
  apply Definable.and
  · apply Definable.imp
    · apply DefinableRel₅.comp (P := flagAt)
      · infer_instance
      · infer_instance
      · infer_instance
      · apply DefinableFunction₂.comp (F := pair)
        · apply DefinableFunction₁.comp (F := pi₁); infer_instance
        apply DefinableFunction₁.comp (F := pi₁); infer_instance
      infer_instance
    apply Definable.not
    apply DefinableRel₄.comp (P := reject)
    · infer_instance
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    infer_instance
  apply Definable.and
  · apply Definable.imp
    · apply DefinableRel₅.comp (P := flagAt)
      · infer_instance
      · infer_instance
      · infer_instance
      · apply DefinableFunction₂.comp (F := pair)
        · apply DefinableFunction₁.comp (F := pi₁); infer_instance
        apply DefinableFunction₁.comp (F := pi₁); infer_instance
      infer_instance
    apply Definable.not
    apply DefinableRel₄.comp (P := observed)
    · infer_instance
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    infer_instance
  apply Definable.and
  · apply Definable.imp
    · apply DefinableRel₅.comp (P := flagAt)
      · infer_instance
      · infer_instance
      · infer_instance
      · apply DefinableFunction₂.comp (F := pair)
        · apply DefinableFunction₁.comp (F := pi₁); infer_instance
        apply DefinableFunction₁.comp (F := pi₁); infer_instance
      infer_instance
    apply Definable.and
    · apply DefinableRel₄.comp (P := observed)
      · infer_instance
      · infer_instance
      · apply DefinableFunction₁.comp (F := pi₂); infer_instance
      apply DefinableFunction₅.comp (F := afterPair)
      · infer_instance
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      · apply DefinableFunction₁.comp (F := pi₂); infer_instance
      · apply DefinableFunction₁.comp (F := pi₂); infer_instance
      infer_instance
    apply Definable.not
    apply DefinableRel₄.comp (P := observed)
    · infer_instance
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₅.comp (F := afterPair)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    infer_instance
  apply Definable.imp
  · apply DefinableRel₅.comp (P := flagAt)
    · infer_instance
    · infer_instance
    · infer_instance
    · apply DefinableFunction₂.comp (F := pair)
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      apply DefinableFunction₁.comp (F := pi₁); infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel₄.comp (P := observed)
    · infer_instance
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₅.comp (F := afterPair)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    infer_instance
  apply Definable.not
  apply DefinableRel₄.comp (P := observed)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableFunction₅.comp (F := afterPair)
  · infer_instance
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · apply DefinableFunction₁.comp (F := pi₂); infer_instance
  · apply DefinableFunction₁.comp (F := pi₂); infer_instance
  infer_instance

local instance cost_def : ℒₒᵣ-function₁[V] cost := by unfold cost unary; definability

def persists (o b p T E : V) :=
  (∀ W, (∀ Z, ((GroundCode.chain o (ht o) ((cost (ht o)) + 1) T W) → ((GroundCode.chain o (ht o) ((cost (ht o)) + 1) W Z) → (reading o b p ⟪T,W⟫ E)))))

instance persists_def : ℒₒᵣ-relation₅[V] persists := by
  unfold persists
  apply Definable.all
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₅.comp (P := GroundCode.chain)
    · infer_instance
    · apply DefinableFunction₁.comp (F := ht); infer_instance
    · apply DefinableFunction₂.comp (F := (· + ·))
      · apply DefinableFunction₁.comp (F := cost)
        apply DefinableFunction₁.comp (F := ht); infer_instance
      infer_instance
    · infer_instance
    infer_instance
  apply Definable.imp
  · apply DefinableRel₅.comp (P := GroundCode.chain)
    · infer_instance
    · apply DefinableFunction₁.comp (F := ht); infer_instance
    · apply DefinableFunction₂.comp (F := (· + ·))
      · apply DefinableFunction₁.comp (F := cost)
        apply DefinableFunction₁.comp (F := ht); infer_instance
      infer_instance
    · infer_instance
    infer_instance
  apply DefinableRel₅.comp (P := reading)
  · infer_instance
  · infer_instance
  · infer_instance
  · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  infer_instance


end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
