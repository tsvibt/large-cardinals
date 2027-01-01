module

public import Cardinals.Triples.RawExtend

/-!
# Growing the array of names and keeping the same realization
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

variable {R : V → V → Prop} {ar : ℒₒᵣ-relation R} {C : Condition V m s}
variable {A : Trial V} {F₀ : Page V} {t : V}

/-- An old condition cannot inspect the unused tail of the name array
on a realized page. Use transport by the identity action. -/
theorem rename_tail (run : Realizes R N C A D b F₀)
    (same : ∀ i < s, zget I i = zget F₀.names i) :
    C.holds A D b ⟨F₀.col,F₀.codes,F₀.entries,I⟩ := by
  have move : Move A F₀.col F₀.col (.unit _ _) :=
    ⟨run.av,run.av,.inr (by intro j _; rw [Action.unit_apply]; exact A.t.table.tie_refl _)⟩
  have shift : Shift A D m s F₀ ⟨F₀.col,F₀.codes,F₀.entries,I⟩ (.unit _ _) := by
    refine ⟨move,fun _ _ => rfl,?_,?_⟩
    · intro i hi
      obtain ⟨param,out,_⟩ := run.ledger i hi
      exact ⟨((par A D _).extend_tied param.1 (A.t.table.tie_refl _) run.av.edge.target.start).symm,
        (A.L.extend_tied out.1 (A.t.table.tie_refl _) run.av.edge.target.start).symm⟩
    intro i hi
    exact (same i hi).trans
      (A.L.extend_tied (run.names i hi).1 (A.t.table.tie_refl _) run.av.edge.target.start).symm
  exact C.carry shift run.seen

def Test.more (test : Test R ar N D C) (ht : s ≤ t) :
    Test R ar N D (C.more le_rfl ht) where
  check := test.check
  defined := test.defined
  correct o u hb hi b T G E I run :=
    test.correct o u hb hi b T G E I
      ⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,
        fun _ hj => run.names _ (hj.trans_le ht),trivial⟩

def Test.both {Q : Condition V m s} (tc : Test R ar N D C) (tq : Test R ar N D Q) :
    Test R ar N D (C.both Q) where
  check o b T X I := tc.check o b T X I ∧ tq.check o b T X I
  defined := Definable.and tc.defined tq.defined
  correct o u hb hi b T G E I run :=
    and_congr (tc.correct o u hb hi b T G E I run) (tq.correct o u hb hi b T G E I run)

def added (N v : V) (C : Condition V m s) (ht : s ≤ t) (Q : Condition V m t) :=
  ((C.both (lock N m s v)).more le_rfl ht).both Q

theorem added_coherent {ht : s ≤ t} {Q : Condition V m t}
    (base : Tokens.room R N (restrict R ar N D (added N v C ht Q)) 0 1 w) :
    Complete N s v w := by
  obtain ⟨M,d,b,F₀,Y,rfl,run,_,path⟩ := base
  have earlier : Realizes R N C M d b F₀ :=
    ⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,
      fun _ hi => run.names _ (hi.trans_le ht),run.seen.2.1.1⟩
  exact exact_of_lock earlier run.seen.2.1.2 (k := 0) (by rw [zero_add]; exact path)

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
