module

public import Cardinals.Triples.MatrixBudget
public import Cardinals.Triples.MatrixSelect

/-!
# A rectangular address space for internal formulas

Allocate one block per formula code and depth. The numeric order of
codes takes priority over depth, including when a binder increases it.
The extra two rows of the rectangle cover the successor encoding and
the strict upper bound. No traversal of an external tree is needed.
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

variable {b c u n m k j v : V}

def limit (b : V) := π₁ b

instance limit_def : ℒₒᵣ-function₁[V] limit := by
  unfold limit
  apply DefinableFunction₁.comp (F := pi₁); infer_instance

def index (b c n : V) := c * (limit b + 1) + n

instance index_def : ℒₒᵣ-function₃[V] index := by
  unfold index
  apply DefinableFunction₂.comp (F := (· + ·))
  · apply DefinableFunction₂.comp (F := (· * ·))
    · infer_instance
    apply DefinableFunction₂.comp (F := (· + ·))
    · apply DefinableFunction₁.comp (F := limit); infer_instance
    infer_instance
  infer_instance

def addr (b c n k : V) := index b c n * 16 + k

instance addr_def : ℒₒᵣ-function₄[V] addr := by
  unfold addr
  apply DefinableFunction₂.comp (F := (· + ·))
  · apply DefinableFunction₂.comp (F := (· * ·))
    · apply DefinableFunction₃.comp (F := index) <;> infer_instance
    infer_instance
  infer_instance

def size (b : V) := addr b (limit b + 1 + 1) 0 0

instance size_def : ℒₒᵣ-function₁[V] size := by
  unfold size
  apply DefinableFunction₄.comp (F := addr)
  · infer_instance
  · apply DefinableFunction₂.comp (F := (· + ·))
    · apply DefinableFunction₂.comp (F := (· + ·))
      · apply DefinableFunction₁.comp (F := limit); infer_instance
      infer_instance
    infer_instance
  · infer_instance
  infer_instance

theorem span {x y z i j : V} (xy : x < y) (iz : i < z) :
    x*z+i < y*z+j := by
  have le : (x+1)*z ≤ y*z :=
    mul_le_mul_of_nonneg_right (lt_iff_succ_le.mp xy) zero_le
  rw [add_mul,one_mul] at le
  exact (add_lt_add_right iz (x*z)).trans_le (le.trans le_self_add)

theorem byCode (lt : u < c) (mn : m ≤ limit b) (k16 : k < 16) :
    addr b u m k < addr b c n j :=
  span (show index b u m < index b c n from span lt (le_iff_lt_succ.mp mn)) k16

theorem byDepth (lt : m < n) (k16 : k < 16) :
    addr b c m k < addr b c n j :=
  span (add_lt_add_right lt (c * (limit b + 1))) k16

theorem byOffset (lt : k < j) : addr b c n k < addr b c n j :=
  add_lt_add_right lt _

theorem inside (hc : c ≤ limit b) (hn : n ≤ limit b) (hk : k < 16) :
    addr b (c+1) n k < size b :=
  byCode (lt_succ_iff_le.mpr (add_le_add_left hc 1)) hn hk

theorem unique {a d : V} (hn : n ≤ limit b) (hm : m ≤ limit b)
    (hk : k < 16) (hj : j < 16)
    (e : addr b a n k = addr b d m j) : a = d ∧ n = m ∧ k = j := by
  rcases lt_trichotomy a d with l|rfl|l
  · exact ((byCode l hn hk).ne e).elim
  · rcases lt_trichotomy n m with l|rfl|l
    · exact ((byDepth l hk).ne e).elim
    · exact ⟨rfl,rfl,add_left_cancel e⟩
    exact ((byDepth l hj).ne e.symm).elim
  exact ((byCode l hm hj).ne e.symm).elim

/-- Arithmetic choice of two numbers uses only equality. -/
def mux (x y a b : V) := open Classical in if x = y then a else b

instance mux_def : ℒₒᵣ-function₄[V] mux := by
  have ar : Language.Definable ℒₒᵣ (fun v : Fin 5 → V =>
      (v 1 = v 2 ∧ v 0 = v 3) ∨ (¬v 1 = v 2 ∧ v 0 = v 4)) := by
    apply Definable.or
    · apply Definable.and
      · apply DefinableRel.comp (P := Eq) <;> infer_instance
      apply DefinableRel.comp (P := Eq) <;> infer_instance
    apply Definable.and
    · apply Definable.not
      apply DefinableRel.comp (P := Eq) <;> infer_instance
    apply DefinableRel.comp (P := Eq) <;> infer_instance
  refine ar.of_iff fun v => ?_
  change v 0 = mux (v 1) (v 2) (v 3) (v 4) ↔ _
  by_cases eq : v 1 = v 2 <;> simp [mux,eq]

end Cardinals.Triples.Code.Internal.MatrixPA.Syntax
end
