module

public import Cardinals.Triples.SyntaxAddress

/-!
# Numerical inputs of the compiler

b stores the cutoff, an allowance array, the trial height, and a bank
indexed by a field and its arguments. The only semantic inputs are
assignment frames, contexts, qualifications and literal tables.
Compound formula answers are never queried in the bank.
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

def allow (b c : V) := zget (π₁ (π₂ b)) c

instance allow_def : ℒₒᵣ-function₂[V] allow := by
  unfold allow
  apply DefinableFunction₂.comp (F := zget)
  · apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  infer_instance

def height (b : V) := π₁ (π₂ (π₂ b))

instance height_def : ℒₒᵣ-function₁[V] height := by
  unfold height
  apply DefinableFunction₁.comp (F := pi₁)
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

def bank (b i v : V) := zget (π₂ (π₂ (π₂ b))) ⟪i,v⟫

instance bank_def : ℒₒᵣ-function₃[V] bank := by
  unfold bank
  apply DefinableFunction₂.comp (F := zget)
  · apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableFunction₂.comp (F := pair) <;> infer_instance

def frame (b n : V) := bank b 0 n

instance frame_def : ℒₒᵣ-function₂[V] frame := by
  unfold frame
  apply DefinableFunction₃.comp (F := bank) <;> infer_instance

def extra (b n : V) := bank b 1 n

instance extra_def : ℒₒᵣ-function₂[V] extra := by
  unfold extra
  apply DefinableFunction₃.comp (F := bank) <;> infer_instance

def hold (b n : V) := bank b 2 n

instance hold_def : ℒₒᵣ-function₂[V] hold := by
  unfold hold
  apply DefinableFunction₃.comp (F := bank) <;> infer_instance

def guardAt (b n c : V) := bank b 3 ⟪n,c⟫

instance guardAt_def : ℒₒᵣ-function₃[V] guardAt := by
  unfold guardAt
  apply DefinableFunction₃.comp (F := bank)
  · infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := pair) <;> infer_instance

def atomAt (b n v s : V) := bank b 4 ⟪n,v,s⟫

instance atomAt_def : ℒₒᵣ-function₄[V] atomAt := by
  unfold atomAt
  apply DefinableFunction₃.comp (F := bank)
  · infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair) <;> infer_instance

def rankAt (b c : V) := allow b c + 1 + 1

instance rankAt_def : ℒₒᵣ-function₂[V] rankAt := by
  unfold rankAt
  apply DefinableFunction₂.comp (F := (· + ·))
  · apply DefinableFunction₂.comp (F := (· + ·))
    · apply DefinableFunction₂.comp (F := allow) <;> infer_instance
    infer_instance
  infer_instance

def leafRow (r d u : V) := ⟪r,d,0,u,0⟫

instance leafRow_def : ℒₒᵣ-function₃[V] leafRow := by
  unfold leafRow
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair) <;> infer_instance

def liftRow (r d u : V) := ⟪r,d,1,u,0⟫

instance liftRow_def : ℒₒᵣ-function₃[V] liftRow := by
  unfold liftRow
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair) <;> infer_instance

def meetRow (r d u v : V) := ⟪r,d,2,u,v⟫

instance meetRow_def : ℒₒᵣ-function₄[V] meetRow := by
  unfold meetRow
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair) <;> infer_instance

def deny (r d u : V) := ⟪r+1,d,3,u,0⟫

instance deny_def : ℒₒᵣ-function₃[V] deny := by
  unfold deny
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair) <;> infer_instance

def projectRow (r d u v : V) := ⟪r,d,4,u,v⟫

instance projectRow_def : ℒₒᵣ-function₄[V] projectRow := by
  unfold projectRow
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair) <;> infer_instance

def here (b z n k : V) := addr b (z+1) n k

instance here_def : ℒₒᵣ-function₄[V] here := by
  unfold here
  apply DefinableFunction₄.comp (F := addr)
  · infer_instance
  · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  · infer_instance
  infer_instance

def widthAt (b z : V) := allow b (z+1)

instance widthAt_def : ℒₒᵣ-function₂[V] widthAt := by
  unfold widthAt
  apply DefinableFunction₂.comp (F := allow)
  · infer_instance
  apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance

def choose (z t u v : V) := mux (π₁ z) t v u

instance choose_def : ℒₒᵣ-function₄[V] choose := by
  unfold choose
  apply DefinableFunction₄.comp (F := mux)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · infer_instance
  · infer_instance
  infer_instance

def yesAt (b z n u : V) := addr b u n (choose z 5 11 12)

instance yesAt_def : ℒₒᵣ-function₄[V] yesAt := by
  unfold yesAt
  apply DefinableFunction₄.comp (F := addr)
  · infer_instance
  · infer_instance
  · infer_instance
  apply DefinableFunction₄.comp (F := choose) <;> infer_instance

def noAt (b z n u : V) := addr b u n (choose z 5 12 11)

instance noAt_def : ℒₒᵣ-function₄[V] noAt := by
  unfold noAt
  apply DefinableFunction₄.comp (F := addr)
  · infer_instance
  · infer_instance
  · infer_instance
  apply DefinableFunction₄.comp (F := choose) <;> infer_instance

def leftCode (z : V) := π₁ (π₂ z)

instance leftCode_def : ℒₒᵣ-function₁[V] leftCode := by
  unfold leftCode
  apply DefinableFunction₁.comp (F := pi₁)
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

def rightCode (z : V) := π₂ (π₂ z)

instance rightCode_def : ℒₒᵣ-function₁[V] rightCode := by
  unfold rightCode
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

def yesBody (b z n : V) := addr b (π₂ z) (n+1) (choose z 6 11 12)

instance yesBody_def : ℒₒᵣ-function₃[V] yesBody := by
  unfold yesBody
  apply DefinableFunction₄.comp (F := addr)
  · infer_instance
  · apply DefinableFunction₁.comp (F := pi₂); infer_instance
  · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  apply DefinableFunction₄.comp (F := choose) <;> infer_instance

def noBody (b z n : V) := addr b (π₂ z) (n+1) (choose z 6 12 11)

instance noBody_def : ℒₒᵣ-function₃[V] noBody := by
  unfold noBody
  apply DefinableFunction₄.comp (F := addr)
  · infer_instance
  · apply DefinableFunction₁.comp (F := pi₂); infer_instance
  · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  apply DefinableFunction₄.comp (F := choose) <;> infer_instance

def allBits (b z n w : V) := under (⟪under (⟪rankAt b (z+1),carrier w⟫ + 1),π₁ (frame b n)⟫ + 1)

instance allBits_def : ℒₒᵣ-function₄[V] allBits := by
  unfold allBits
  apply DefinableFunction₁.comp (F := under)
  apply DefinableFunction₂.comp (F := (· + ·))
  · apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₁.comp (F := under)
      apply DefinableFunction₂.comp (F := (· + ·))
      · apply DefinableFunction₂.comp (F := pair)
        · apply DefinableFunction₂.comp (F := rankAt)
          · infer_instance
          apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
        apply DefinableFunction₁.comp (F := carrier); infer_instance
      infer_instance
    apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₂.comp (F := frame) <;> infer_instance
  infer_instance

end Cardinals.Triples.Code.Internal.MatrixPA.Syntax
end
