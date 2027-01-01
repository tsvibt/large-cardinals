module

public import Cardinals.Triples.SyntaxBank

/-!
# Instruction blocks for the eight Foundation constructors

Offsets 11 and 12 contain the signed answers. Offsets 13 and 14
reject them. The double negation in a positive existential applies
to the projected conjunction of the guard and the body. Disjunction
and universal quantification reverse both inputs and outputs.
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

def trial (b : V) := bank b 5 0

instance trial_def : ℒₒᵣ-function₁[V] trial := by
  unfold trial
  apply DefinableFunction₃.comp (F := bank) <;> infer_instance

def binaryAt9 (b z n k : V) :=
  mux k 9 (meetRow ((widthAt b z)+1) (frame b n) (here b z n 7) (here b z n 8))
    (mux k 11 (deny ((widthAt b z)+1) (frame b n) (here b z n (choose z 5 6 9)))
    (mux k 12 (deny ((widthAt b z)+1) (frame b n) (here b z n (choose z 5 9 6))) 0))

instance binaryAt9_def : ℒₒᵣ-function₄[V] binaryAt9 := by
  unfold binaryAt9
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₄.comp (F := meetRow)
    · apply DefinableFunction₂.comp (F := (· + ·))
      · apply DefinableFunction₂.comp (F := widthAt) <;> infer_instance
      infer_instance
    · apply DefinableFunction₂.comp (F := frame) <;> infer_instance
    · apply DefinableFunction₄.comp (F := here) <;> infer_instance
    apply DefinableFunction₄.comp (F := here) <;> infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := deny)
    · apply DefinableFunction₂.comp (F := (· + ·))
      · apply DefinableFunction₂.comp (F := widthAt) <;> infer_instance
      infer_instance
    · apply DefinableFunction₂.comp (F := frame) <;> infer_instance
    apply DefinableFunction₄.comp (F := here)
    · infer_instance
    · infer_instance
    · infer_instance
    apply DefinableFunction₄.comp (F := choose) <;> infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := deny)
    · apply DefinableFunction₂.comp (F := (· + ·))
      · apply DefinableFunction₂.comp (F := widthAt) <;> infer_instance
      infer_instance
    · apply DefinableFunction₂.comp (F := frame) <;> infer_instance
    apply DefinableFunction₄.comp (F := here)
    · infer_instance
    · infer_instance
    · infer_instance
    apply DefinableFunction₄.comp (F := choose) <;> infer_instance
  infer_instance

def binaryAt5 (b z n k : V) :=
  mux k 5 (meetRow (widthAt b z) (frame b n) (here b z n 1) (here b z n 3))
    (mux k 6 (deny (widthAt b z) (frame b n) (here b z n 5))
    (mux k 7 (deny (widthAt b z) (frame b n) (here b z n 2))
    (mux k 8 (deny (widthAt b z) (frame b n) (here b z n 4)) (binaryAt9 b z n k))))

instance binaryAt5_def : ℒₒᵣ-function₄[V] binaryAt5 := by
  unfold binaryAt5
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₄.comp (F := meetRow)
    · apply DefinableFunction₂.comp (F := widthAt) <;> infer_instance
    · apply DefinableFunction₂.comp (F := frame) <;> infer_instance
    · apply DefinableFunction₄.comp (F := here) <;> infer_instance
    apply DefinableFunction₄.comp (F := here) <;> infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := deny)
    · apply DefinableFunction₂.comp (F := widthAt) <;> infer_instance
    · apply DefinableFunction₂.comp (F := frame) <;> infer_instance
    apply DefinableFunction₄.comp (F := here) <;> infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := deny)
    · apply DefinableFunction₂.comp (F := widthAt) <;> infer_instance
    · apply DefinableFunction₂.comp (F := frame) <;> infer_instance
    apply DefinableFunction₄.comp (F := here) <;> infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := deny)
    · apply DefinableFunction₂.comp (F := widthAt) <;> infer_instance
    · apply DefinableFunction₂.comp (F := frame) <;> infer_instance
    apply DefinableFunction₄.comp (F := here) <;> infer_instance
  apply DefinableFunction₄.comp (F := binaryAt9) <;> infer_instance

def binaryAt (b z n k : V) :=
  mux k 1 (liftRow (widthAt b z) (frame b n) (yesAt b z n (leftCode z)))
    (mux k 2 (liftRow (widthAt b z) (frame b n) (noAt b z n (leftCode z)))
    (mux k 3 (liftRow (widthAt b z) (frame b n) (yesAt b z n (rightCode z)))
    (mux k 4 (liftRow (widthAt b z) (frame b n) (noAt b z n (rightCode z))) (binaryAt5 b z n k))))

instance binaryAt_def : ℒₒᵣ-function₄[V] binaryAt := by
  unfold binaryAt
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := liftRow)
    · apply DefinableFunction₂.comp (F := widthAt) <;> infer_instance
    · apply DefinableFunction₂.comp (F := frame) <;> infer_instance
    apply DefinableFunction₄.comp (F := yesAt)
    · infer_instance
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := leftCode); infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := liftRow)
    · apply DefinableFunction₂.comp (F := widthAt) <;> infer_instance
    · apply DefinableFunction₂.comp (F := frame) <;> infer_instance
    apply DefinableFunction₄.comp (F := noAt)
    · infer_instance
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := leftCode); infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := liftRow)
    · apply DefinableFunction₂.comp (F := widthAt) <;> infer_instance
    · apply DefinableFunction₂.comp (F := frame) <;> infer_instance
    apply DefinableFunction₄.comp (F := yesAt)
    · infer_instance
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := rightCode); infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := liftRow)
    · apply DefinableFunction₂.comp (F := widthAt) <;> infer_instance
    · apply DefinableFunction₂.comp (F := frame) <;> infer_instance
    apply DefinableFunction₄.comp (F := noAt)
    · infer_instance
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := rightCode); infer_instance
  apply DefinableFunction₄.comp (F := binaryAt5) <;> infer_instance

def binderAt9 (b z n k : V) :=
  mux k 9 (meetRow ((widthAt b z)+1) (frame b (n+1)) (here b z n 4) (here b z n 8))
    (mux k 10 (projectRow ((widthAt b z)+1) (frame b n) (here b z n 9) (extra b n))
    (mux k 11 (deny ((widthAt b z)+1) (frame b n) (here b z n (choose z 6 7 10)))
    (mux k 12 (deny ((widthAt b z)+1) (frame b n) (here b z n (choose z 6 10 7))) 0)))

instance binderAt9_def : ℒₒᵣ-function₄[V] binderAt9 := by
  unfold binderAt9
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₄.comp (F := meetRow)
    · apply DefinableFunction₂.comp (F := (· + ·))
      · apply DefinableFunction₂.comp (F := widthAt) <;> infer_instance
      infer_instance
    · apply DefinableFunction₂.comp (F := frame)
      · infer_instance
      apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    · apply DefinableFunction₄.comp (F := here) <;> infer_instance
    apply DefinableFunction₄.comp (F := here) <;> infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₄.comp (F := projectRow)
    · apply DefinableFunction₂.comp (F := (· + ·))
      · apply DefinableFunction₂.comp (F := widthAt) <;> infer_instance
      infer_instance
    · apply DefinableFunction₂.comp (F := frame) <;> infer_instance
    · apply DefinableFunction₄.comp (F := here) <;> infer_instance
    apply DefinableFunction₂.comp (F := extra) <;> infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := deny)
    · apply DefinableFunction₂.comp (F := (· + ·))
      · apply DefinableFunction₂.comp (F := widthAt) <;> infer_instance
      infer_instance
    · apply DefinableFunction₂.comp (F := frame) <;> infer_instance
    apply DefinableFunction₄.comp (F := here)
    · infer_instance
    · infer_instance
    · infer_instance
    apply DefinableFunction₄.comp (F := choose) <;> infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := deny)
    · apply DefinableFunction₂.comp (F := (· + ·))
      · apply DefinableFunction₂.comp (F := widthAt) <;> infer_instance
      infer_instance
    · apply DefinableFunction₂.comp (F := frame) <;> infer_instance
    apply DefinableFunction₄.comp (F := here)
    · infer_instance
    · infer_instance
    · infer_instance
    apply DefinableFunction₄.comp (F := choose) <;> infer_instance
  infer_instance

def binderAt5 (b z n k : V) :=
  mux k 5 (meetRow (widthAt b z) (frame b (n+1)) (here b z n 3) (here b z n 1))
    (mux k 6 (projectRow (widthAt b z) (frame b n) (here b z n 5) (extra b n))
    (mux k 7 (deny (widthAt b z) (frame b n) (here b z n 6))
    (mux k 8 (deny (widthAt b z) (frame b (n+1)) (here b z n 2)) (binderAt9 b z n k))))

instance binderAt5_def : ℒₒᵣ-function₄[V] binderAt5 := by
  unfold binderAt5
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₄.comp (F := meetRow)
    · apply DefinableFunction₂.comp (F := widthAt) <;> infer_instance
    · apply DefinableFunction₂.comp (F := frame)
      · infer_instance
      apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    · apply DefinableFunction₄.comp (F := here) <;> infer_instance
    apply DefinableFunction₄.comp (F := here) <;> infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₄.comp (F := projectRow)
    · apply DefinableFunction₂.comp (F := widthAt) <;> infer_instance
    · apply DefinableFunction₂.comp (F := frame) <;> infer_instance
    · apply DefinableFunction₄.comp (F := here) <;> infer_instance
    apply DefinableFunction₂.comp (F := extra) <;> infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := deny)
    · apply DefinableFunction₂.comp (F := widthAt) <;> infer_instance
    · apply DefinableFunction₂.comp (F := frame) <;> infer_instance
    apply DefinableFunction₄.comp (F := here) <;> infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := deny)
    · apply DefinableFunction₂.comp (F := widthAt) <;> infer_instance
    · apply DefinableFunction₂.comp (F := frame)
      · infer_instance
      apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    apply DefinableFunction₄.comp (F := here) <;> infer_instance
  apply DefinableFunction₄.comp (F := binderAt9) <;> infer_instance

def binderAt (b z n k : V) :=
  mux k 1 (liftRow (widthAt b z) (frame b (n+1)) (yesBody b z n))
    (mux k 2 (liftRow (widthAt b z) (frame b (n+1)) (noBody b z n))
    (mux k 3 (leafRow (widthAt b z) (frame b (n+1)) (guardAt b n (z+1)))
    (mux k 4 (liftRow ((widthAt b z)+1) (frame b (n+1)) (here b z n 3)) (binderAt5 b z n k))))

instance binderAt_def : ℒₒᵣ-function₄[V] binderAt := by
  unfold binderAt
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := liftRow)
    · apply DefinableFunction₂.comp (F := widthAt) <;> infer_instance
    · apply DefinableFunction₂.comp (F := frame)
      · infer_instance
      apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    apply DefinableFunction₃.comp (F := yesBody) <;> infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := liftRow)
    · apply DefinableFunction₂.comp (F := widthAt) <;> infer_instance
    · apply DefinableFunction₂.comp (F := frame)
      · infer_instance
      apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    apply DefinableFunction₃.comp (F := noBody) <;> infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := leafRow)
    · apply DefinableFunction₂.comp (F := widthAt) <;> infer_instance
    · apply DefinableFunction₂.comp (F := frame)
      · infer_instance
      apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    apply DefinableFunction₃.comp (F := guardAt)
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := liftRow)
    · apply DefinableFunction₂.comp (F := (· + ·))
      · apply DefinableFunction₂.comp (F := widthAt) <;> infer_instance
      infer_instance
    · apply DefinableFunction₂.comp (F := frame)
      · infer_instance
      apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    apply DefinableFunction₄.comp (F := here) <;> infer_instance
  apply DefinableFunction₄.comp (F := binderAt5) <;> infer_instance

def literalPos (b z n : V) :=
  mux (π₁ z) 2 (allBits b z n (trial b))
    (mux (π₁ z) 3 0 (atomAt b n (π₂ z) (choose z 1 0 1)))

instance literalPos_def : ℒₒᵣ-function₃[V] literalPos := by
  unfold literalPos
  apply DefinableFunction₄.comp (F := mux)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · infer_instance
  · apply DefinableFunction₄.comp (F := allBits)
    · infer_instance
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := trial); infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · infer_instance
  · infer_instance
  apply DefinableFunction₄.comp (F := atomAt)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableFunction₄.comp (F := choose) <;> infer_instance

def literalNeg (b z n : V) :=
  mux (π₁ z) 2 0
    (mux (π₁ z) 3 (allBits b z n (trial b)) (atomAt b n (π₂ z) (choose z 1 1 0)))

instance literalNeg_def : ℒₒᵣ-function₃[V] literalNeg := by
  unfold literalNeg
  apply DefinableFunction₄.comp (F := mux)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · infer_instance
  · infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · infer_instance
  · apply DefinableFunction₄.comp (F := allBits)
    · infer_instance
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := trial); infer_instance
  apply DefinableFunction₄.comp (F := atomAt)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableFunction₄.comp (F := choose) <;> infer_instance

def literalAt (b z n k : V) :=
  mux k 11 (leafRow (rankAt b (z+1)) (frame b n) (literalPos b z n))
    (mux k 12 (leafRow (rankAt b (z+1)) (frame b n) (literalNeg b z n)) 0)

instance literalAt_def : ℒₒᵣ-function₄[V] literalAt := by
  unfold literalAt
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := leafRow)
    · apply DefinableFunction₂.comp (F := rankAt)
      · infer_instance
      apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    · apply DefinableFunction₂.comp (F := frame) <;> infer_instance
    apply DefinableFunction₃.comp (F := literalPos) <;> infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := leafRow)
    · apply DefinableFunction₂.comp (F := rankAt)
      · infer_instance
      apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    · apply DefinableFunction₂.comp (F := frame) <;> infer_instance
    apply DefinableFunction₃.comp (F := literalNeg) <;> infer_instance
  infer_instance

def kindAt (b z n k : V) :=
  mux (π₁ z) 4 (binaryAt b z n k)
    (mux (π₁ z) 5 (binaryAt b z n k)
    (mux (π₁ z) 6 (binderAt b z n k)
    (mux (π₁ z) 7 (binderAt b z n k) (literalAt b z n k))))

instance kindAt_def : ℒₒᵣ-function₄[V] kindAt := by
  unfold kindAt
  apply DefinableFunction₄.comp (F := mux)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · infer_instance
  · apply DefinableFunction₄.comp (F := binaryAt) <;> infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · infer_instance
  · apply DefinableFunction₄.comp (F := binaryAt) <;> infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · infer_instance
  · apply DefinableFunction₄.comp (F := binderAt) <;> infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · infer_instance
  · apply DefinableFunction₄.comp (F := binderAt) <;> infer_instance
  apply DefinableFunction₄.comp (F := literalAt) <;> infer_instance

def instruction (b z n k : V) :=
  mux k 0 (leafRow (height b) (frame b n) (hold b n))
    (mux k 13 (deny (rankAt b (z+1)) (frame b n) (here b z n 11))
    (mux k 14 (deny (rankAt b (z+1)) (frame b n) (here b z n 12)) (kindAt b z n k)))

instance instruction_def : ℒₒᵣ-function₄[V] instruction := by
  unfold instruction
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := leafRow)
    · apply DefinableFunction₁.comp (F := height); infer_instance
    · apply DefinableFunction₂.comp (F := frame) <;> infer_instance
    apply DefinableFunction₂.comp (F := hold) <;> infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := deny)
    · apply DefinableFunction₂.comp (F := rankAt)
      · infer_instance
      apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    · apply DefinableFunction₂.comp (F := frame) <;> infer_instance
    apply DefinableFunction₄.comp (F := here) <;> infer_instance
  apply DefinableFunction₄.comp (F := mux)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := deny)
    · apply DefinableFunction₂.comp (F := rankAt)
      · infer_instance
      apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    · apply DefinableFunction₂.comp (F := frame) <;> infer_instance
    apply DefinableFunction₄.comp (F := here) <;> infer_instance
  apply DefinableFunction₄.comp (F := kindAt) <;> infer_instance

end Cardinals.Triples.Code.Internal.MatrixPA.Syntax
end
