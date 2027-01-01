module

public import Cardinals.Triples.ClauseBits

/-!
# Orient the compiler uniformly for existential and universal requests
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

open Classical in
def opposite (z : V) : V := if z = 0 then 1 else 0

theorem not_chosen {P : V → Prop} :
    Chosen P (opposite z) c n I ↔ ¬Chosen P z c n I := by
  by_cases hz : z = 0 <;> simp [Chosen,opposite,hz]

theorem slot_tags (z : V) : Tags (slot z) (slot (opposite z)) := by
  by_cases hz : z = 0 <;> simp [Tags,slot,opposite,hz]

def Quant (z c u : V) := (z = 0 ∧ c = qqExs u) ∨ (z ≠ 0 ∧ c = qqAll u)

theorem Quant.lt (op : Quant z c u) : u < c := by
  rcases op with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp

theorem Quant.block (op : Quant z c u) (fit : Fit b c n) :
    BindBlock b (compile b) c n u (slot z) (slot (opposite z)) := by
  rcases op with ⟨hz,rfl⟩ | ⟨hz,rfl⟩
  · have out := (compiled b).existential (z := ⟪7,u⟫) fit.code fit.depth (by rw [pi₁_pair])
    rw [pi₂_pair] at out
    simp [slot,opposite,hz]
    exact out
  have out := (compiled b).universal (z := ⟪6,u⟫) fit.code fit.depth (by rw [pi₁_pair])
  rw [pi₂_pair] at out
  simp [slot,opposite,hz]
  exact out

def BinaryOp (z c u v : V) := (z = 0 ∧ c = qqAnd u v) ∨ (z ≠ 0 ∧ c = qqOr u v)

theorem BinaryOp.lt (op : BinaryOp z c u v) : u < c ∧ v < c := by
  rcases op with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp

theorem BinaryOp.block (op : BinaryOp z c u v) (fit : Fit b c n) :
    ConjBlock b (compile b) c n u v (slot z) (slot (opposite z)) := by
  rcases op with ⟨hz,rfl⟩ | ⟨hz,rfl⟩
  · have out := (compiled b).conjunction (z := ⟪4,u,v⟫) fit.code fit.depth (by rw [pi₁_pair])
    simp only [pi₂_pair,pi₁_pair] at out
    simp [slot,opposite,hz]
    exact out
  have out := (compiled b).disjunction (z := ⟪5,u,v⟫) fit.code fit.depth (by rw [pi₁_pair])
  simp only [pi₂_pair,pi₁_pair] at out
  simp [slot,opposite,hz]
  exact out

variable {t : Valid false (graph w) (unit w) (carrier w)}
    {L : Slots t (point t B H)} {E : RankTest L r}

theorem gives_bit (out : Gives (compile b) (addr b c n i) (frame b n) E)
    (col : Column t h T) (low : r ≤ h) (ok : L.valid (point t T 0) q) :
    bitAt b i ⟪c,n,T,q⟫ ↔ E.holds T q := by
  simp only [bitAt,pi₁_pair,pi₂_pair]
  exact out.2.2.2 (col.truncate low) ok

variable {R : V → V → Prop} {ar : ℒₒᵣ-relation R} {A : Trial V}
    {C : Condition V m s} {F₀ : Page V}

theorem limits (run : Realizes R N C A D b F₀) (fit : fitsAt N c n) :
    Fit b c n ∧ allow b c+1+1 < A.h ∧ charge (allow b c) < A.h := by
  have hc : Fit b c n := fit.1.trans run.bank.1.2.1.ge
  have room := run.bank.1.2.2.2.2.1
  exact ⟨hc,(room.high hc.code).trans_eq run.bank.1.2.2.1,
    (room c hc.code).1.trans_eq run.bank.1.2.2.1⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
