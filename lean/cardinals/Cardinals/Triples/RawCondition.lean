module

public import Cardinals.Triples.RawLedger
public import Cardinals.Triples.RawUniform

/-!
# A general arithmetic recognition theorem for conditions with a retained ledger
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

variable (R : V → V → Prop) (ar : ℒₒᵣ-relation R) (N D : V)
  (C : Condition V m s)

/-- Keep the certificate as a permanent condition while the actual
column, names and records move. -/
def restrict : Condition V m s where
  holds A d b F₀ := certified R ar N D A d b ∧ C.holds A d b F₀
  carry go old := ⟨old.1,C.carry go old.2⟩

/-- A well-formed page without any additional requirements. -/
def freePage (m s : V) : Condition V m s where
  holds _ _ _ _ := True
  carry _ _ := trivial

/-- Only a numerical test on the visible page is required. The arithmetic
recognition of the compiler and retained ledger is shared by all tests. -/
structure Test where
  check : V → V → V → V → V → Prop
  defined : ℒₒᵣ-relation₅ check
  correct : ∀ (o : V)
    (t : Valid false (graph (worldOf o)) (unit (worldOf o)) (carrier (worldOf o)))
    (hb : (point t (start o) (ht o)).val = base (worldOf o))
    (hi : 5+1 ≤ ht o) (b T G E I : V),
      Realizes R N (freePage m s) (trial R ar t hb hi) D b ⟨T,G,E,I⟩ →
      (check o b T ⟪G,E⟫ I ↔ C.holds (trial R ar t hb hi) D b ⟨T,G,E,I⟩)

def attainable (m s : V) (test : V → V → V → V → V → Prop) (h k v : V) :=
  ∃ o b T I G E, v = Tokens.frame D b T I ∧ ready R N D o b ∧ spaceAt o T h k ∧
    keptList D m o b T G E ∧ earlier o m T E ∧ named o s T I ∧ test o b T ⟪G,E⟫ I

include ar in
theorem attainable_def (m s : V) {test : V → V → V → V → V → Prop}
    (ok : ℒₒᵣ-relation₅ test) : ℒₒᵣ-relation₃ (attainable R N D m s test) := by
  have := ready_def R ar
  have := frame_def (V := V)
  unfold attainable
  apply Definable.exs
  apply Definable.exs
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
  · apply DefinableRel₄.comp (P := spaceAt) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₅.comp (P := keptList D m) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₄.comp (P := earlier) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₄.comp (P := named) <;> infer_instance
  apply DefinableRel₅.comp (P := test)
  · infer_instance
  · infer_instance
  · infer_instance
  · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  infer_instance

variable (Q : Test R ar N D C)

theorem attainable_iff (size : Enough D N) (h k v : V) :
    attainable R N D m s Q.check h k v ↔
      Tokens.room R N (restrict R ar N D C) h k v := by
  constructor
  · rintro ⟨o,b,T,I,G,E,rfl,⟨t,hi,basePt,col,ok⟩,space,old,below,names,hit⟩
    have hb : (point t (start o) (ht o)).val = base (worldOf o) := by
      rw [GroundCode.entry_eq t] at basePt
      exact basePt
    let M := trial R ar t hb hi
    have startCol := (GroundCode.column_iff t _ _).mp col
    have bank := sound R ar t hb hi size startCol ok
    obtain ⟨av,high,Y,path⟩ := (space_iff t T h k).mp space
    have bare : Realizes R N (freePage m s) M D b ⟨T,G,E,I⟩ := ⟨rfl,startCol,bank,av,
      (list_iff R ar t hb hi _ _ _ _ _ _).mp old,
      (earlier_iff R ar t hb hi _ _ _).mp below,
      (named_iff R ar t hb hi _ _ _).mp names,
      trivial⟩
    exact ⟨M,D,b,⟨T,G,E,I⟩,Y,rfl,⟨rfl,startCol,bank,av,bare.ledger,bare.below,bare.names,
      ⟨rfl,o,t,hb,hi,rfl,ok⟩,(Q.correct o t hb hi b T G E I bare).mp hit⟩,high,path⟩
  rintro ⟨M,d,b,⟨T,G,E,I⟩,Y,rfl,run,high,path⟩
  obtain ⟨⟨rfl,o,t,hb,hi,rfl,ok⟩,hit⟩ := run.seen
  have basePt : GroundCode.entry o (start o) (ht o) = base (worldOf o) := by
    rw [GroundCode.entry_eq t]
    exact hb
  exact ⟨o,b,T,I,G,E,rfl,⟨t,hi,basePt,(GroundCode.column_iff t _ _).mpr run.baseCol,ok⟩,
    (space_iff t _ _ _).mpr ⟨run.av,high,Y,path⟩,
    (list_iff R ar t hb hi _ _ _ _ _ _).mpr run.ledger,
    (earlier_iff R ar t hb hi _ _ _).mpr run.below,
    (named_iff R ar t hb hi _ _ _).mpr run.names,
    (Q.correct o t hb hi b T G E I
      ⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,run.names,trivial⟩).mpr hit⟩

include Q in
theorem tested_room (size : Enough D N) :
    ℒₒᵣ-relation₃ (Tokens.room R N (restrict R ar N D C)) :=
  (attainable_def R ar N D m s Q.defined).of_iff fun v =>
    (attainable_iff R ar N D C Q size (v 0) (v 1) (v 2)).symm

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
