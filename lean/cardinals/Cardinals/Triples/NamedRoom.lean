module

public import Cardinals.Triples.NamedMove

/-!
# Counting blocks of future edges and realizing open conditions
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 3500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace Prior
open Records OnePair ArithmeticRecord SavedRecord Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax

variable {w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y : V}

namespace TrialOrder
namespace Named

variable {s P E G J I L M : V} {A : Trial V}

/-- Reserve one extra edge per insertion. It places even the tops of
arbitrary named witnesses strictly below the next cutoff. -/
def blocks (h k : V) := (insertLength h 0 + 1) * k

theorem blocks_def : ℒₒᵣ-function₂[V] blocks := by
  unfold blocks insertLength frontSize cost unary
  definability

theorem insert_blocks (h k : V) :
    blocks h (k+1) = insertLength h (blocks h k)+1 := by
  unfold blocks
  rw [mul_add,mul_one]
  unfold insertLength
  rw [add_zero]
  ac_rfl

theorem decision_blocks (h k : V) :
    blocks h k + 1 + blocks h k ≤ blocks h (k+1+k) := by
  unfold blocks
  rw [mul_add,mul_add,mul_one]
  exact add_le_add_left (add_le_add_right le_add_self _) _

/-- The bounds are the only parts of the room test needed for reusing
the same trial at smaller demands. The full ledger is kept separately. -/
def space (floor k h l : V) := floor ≤ h ∧ blocks h k ≤ l

theorem space_def : ℒₒᵣ-relation₄[V] space := by
  have := blocks_def (V := V)
  unfold space
  apply Definable.and
  · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
  apply DefinableRel.comp (P := (· ≤ ·))
  · apply DefinableFunction₂.comp (F := blocks) <;> infer_instance
  infer_instance

theorem space.reduce (hh : i ≤ j) (hk : k ≤ m) (ok : space j m h l) : space i k h l :=
  ⟨hh.trans ok.1,(mul_le_mul_of_nonneg_left hk zero_le).trans ok.2⟩

variable {R : V → V → Prop} {C : Condition V m s} {F₀ : Page V}

structure Realizes (R : V → V → Prop) (N : V) (C : Condition V m s)
    (A : Trial V) (D b : V) (F₀ : Page V) : Prop where
  rel : A.rel = R
  baseCol : Column A.t A.H A.B
  bank : Ordered A N D b
  av : Available A.t A.H A.h A.B F₀.col
  ledger : Ledger A D b F₀.codes m F₀.col F₀.entries
  below : TopsBelow A m F₀.col F₀.entries
  names : Names A s F₀.col F₀.names
  seen : C.holds A D b F₀

def Possible (R : V → V → Prop) (N : V) (C : Condition V m s) (h k : V) :=
  ∃ (A : Trial V) (D b : V) (F₀ : Page V) (Y : V), Realizes R N C A D b F₀ ∧
    h ≤ A.h ∧ Chain A.t A.h (blocks A.h k) F₀.col Y

def Open (R : V → V → Prop) (N : V) (C : Condition V m s) :=
  ∀ h k, Possible R N C h k

theorem Possible.shrink (ok : Possible R N C h k) (hi : i ≤ h) (hj : j ≤ k) :
    Possible R N C i j := by
  obtain ⟨M,D,b,F₀,Y,run,high,room⟩ := ok
  have le : blocks M.h j ≤ blocks M.h k := mul_le_mul_of_nonneg_left hj zero_le
  obtain ⟨W,path,_⟩ := room.split_at le
  exact ⟨M,D,b,F₀,W,run,hi.trans high,path⟩

theorem Possible.old {hi : m ≤ i} {hj : s ≤ j} {Q : Condition V i j}
    (ok : Possible R N ((C.more hi hj).both Q) h k) : Possible R N C h k := by
  obtain ⟨M,D,b,F₀,Y,run,high,room⟩ := ok
  exact ⟨M,D,b,F₀,Y,⟨run.rel,run.baseCol,run.bank,run.av,
    fun _ hx => run.ledger _ (hx.trans_le hi),fun _ hx => run.below _ (hx.trans_le hi),
    fun _ hx => run.names _ (hx.trans_le hj),run.seen.1⟩,high,room⟩

/-- One common column at which all old labels have crossed an edge.
This is used before installing a new record. -/
theorem Realizes.advance (run : Realizes R N C A D b F₀)
    (edge : Edge A.t A.h F₀.col U) :
    ∃ G J, Realizes R N C A D b ⟨U,F₀.codes,G,J⟩ ∧
      Maps A s F₀.col F₀.names U J (.unit _ _) := by
  have go : Move A F₀.col U (.unit _ _) :=
    ⟨run.av,run.av.next edge,.inl ⟨edge,rfl⟩⟩
  obtain ⟨G,kept,act⟩ := ledger_step A run.ledger run.av edge
  obtain ⟨J,valid,same⟩ := go.names run.names
  have shift : Shift A D m s F₀ ⟨U,F₀.codes,G,J⟩ (.unit _ _) :=
    ⟨go,fun _ _ => rfl,act,same⟩
  exact ⟨G,J,⟨run.rel,run.baseCol,run.bank,go.dst,kept,
    earlier_move A run.ledger run.below act go.le edge.target,valid,C.carry shift run.seen⟩,same⟩

end Named
end TrialOrder
end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
