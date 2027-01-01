module

public import Cardinals.Triples.RawSupply

/-!
# Arithmetic recognition of projected frames for a concrete open condition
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

variable (R : V → V → Prop) (ar : ℒₒᵣ-relation R) (N D s : V)

/-- We only use trials of full height, with this width parameter and
a bank built from the numerical certificate. Moves preserve all three. -/
def certified (A : Trial V) (d b : V) :=
  d = D ∧ ∃ o : V,
    ∃ t : Valid false (graph (worldOf o)) (unit (worldOf o)) (carrier (worldOf o)),
    ∃ hb : (point t (start o) (ht o)).val = base (worldOf o),
    ∃ hi : 5+1 ≤ ht o, A = trial R ar t hb hi ∧ cert R N D o b

def baseCondition : Condition V 0 (s+1) where
  holds A d b F₀ := certified R ar N D A d b ∧
    ∀ i ≤ s, A.Number F₀.col i (zget F₀.names i)
  carry := by
    intro M d b F₀ F₁ g go old
    refine ⟨old.1,?_⟩
    intro i hi
    rw [go.names i (lt_succ_iff_le.mpr hi)]
    exact Common.transport M (old.2 i hi) g go.move.le go.move.dst.edge.target.start

/-- Actual arithmetic recognition. Neither a trial nor a higher-order
test is quantified over in this predicate. -/
def recognized (h k v : V) :=
  ∃ o b T I, v = Tokens.frame D b T I ∧ ready R N D o b ∧
    numerals s o T I ∧ spaceAt o T h k

local instance frame_def : ℒₒᵣ-function₄[V] Tokens.frame := by
  unfold Tokens.frame
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair) <;> infer_instance

include ar in
theorem recognized_def : ℒₒᵣ-relation₃ (recognized R N D s) := by
  have := ready_def R ar
  unfold recognized
  apply Definable.exs
  apply Definable.exs
  apply Definable.exs
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₄.comp (F := Tokens.frame) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₄.comp (P := ready R) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₄.comp (P := numerals) <;> infer_instance
  apply DefinableRel₄.comp (P := spaceAt) <;> infer_instance

variable (t : Valid false (graph (worldOf o)) (unit (worldOf o)) (carrier (worldOf o)))
  (hb : (point t (start o) (ht o)).val = base (worldOf o))

variable (hi : 5+1 ≤ ht o)

theorem numerals_iff (T I : V) : numerals s o T I ↔
    ∀ i ≤ s, (trial R ar t hb hi).Number T i (zget I i) := by
  simp only [numerals,member_iff t hb,guard_iff t hb (plain V),GroundCode.entry_eq t]
  rfl

include t in
theorem space_iff (T h k : V) : spaceAt o T h k ↔
    Available t (ht o) (ht o) (start o) T ∧ h ≤ ht o ∧
      ∃ Y, Chain t (ht o) (blocks (ht o) k) T Y := by
  simp only [spaceAt,liveCol_iff t,GroundCode.chain_iff t]
  rfl

theorem recognize_iff (size : Enough D N) (h k v : V) :
    recognized R N D s h k v ↔ Tokens.room R N (baseCondition R ar N D s) h k v := by
  constructor
  · rintro ⟨o,b,T,I,rfl,⟨t,hi,basePt,col,ok⟩,nums,space⟩
    have hb : (point t (start o) (ht o)).val = base (worldOf o) := by
      rw [GroundCode.entry_eq t] at basePt
      exact basePt
    let M := trial R ar t hb hi
    have startCol := (GroundCode.column_iff t _ _).mp col
    have bank := sound R ar t hb hi size startCol ok
    have num := (numerals_iff R ar s t hb hi T I).mp nums
    obtain ⟨av,high,Y,path⟩ := (space_iff t T h k).mp space
    have named : Names M (s+1) T I := by
      intro i h
      have x := num _ (lt_succ_iff_le.mp h)
      exact ⟨x.1,x.2.1⟩
    exact ⟨M,D,b,⟨T,0,0,I⟩,Y,rfl,⟨rfl,startCol,bank,av,by simp [Ledger],by simp [TopsBelow],
      named,⟨rfl,o,t,hb,hi,rfl,ok⟩,num⟩,high,path⟩
  rintro ⟨M,d,b,F₀,Y,rfl,run,high,path⟩
  obtain ⟨⟨rfl,o,t,hb,hi,rfl,ok⟩,num⟩ := run.seen
  have basePt : GroundCode.entry o (start o) (ht o) = base (worldOf o) := by
    rw [GroundCode.entry_eq t]
    exact hb
  exact ⟨o,b,F₀.col,F₀.names,rfl,⟨t,hi,basePt,(GroundCode.column_iff t _ _).mpr run.baseCol,ok⟩,
    (numerals_iff R ar s t hb hi _ _).mpr num,(space_iff t _ _ _).mpr ⟨run.av,high,Y,path⟩⟩

theorem room_arithmetic (size : Enough D N) :
    ℒₒᵣ-relation₃ (Tokens.room R N (baseCondition R ar N D s)) :=
  (recognized_def R ar N D s).of_iff fun v => (recognize_iff R ar N D s size (v 0) (v 1) (v 2)).symm

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
