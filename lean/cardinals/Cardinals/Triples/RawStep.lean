module

public import Cardinals.Triples.RawForget

/-!
# An exact transition test between two reference codes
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
variable {t : V}

/-- A proposed enlarged reference which is active over the original
condition can recover all requirements of this particular extension. -/
theorem recover (ht : s ≤ t) (next : Active R ar N D (C.more le_rfl ht) w)
    (same : Complete N s v w) (hit : hits N t S w) :
    Open R N (restrict R ar N D (added N v C ht (Tokens.book N m t S))) := by
  intro h k
  obtain ⟨M,d,b,F₀,Y,run,high,path⟩ := next.2.2.2 h k
  have base : Realizes R N (C.more le_rfl ht) M d b F₀ :=
    ⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,run.names,run.seen.2.1⟩
  have cert : Realizes R N (restrict R ar N D (C.more le_rfl ht)) M d b F₀ :=
    ⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,run.names,run.seen.1,run.seen.2.1⟩
  have old := restrict_lock ht base run.seen.2.2 same
  have seen := hits_of_lock next.2.2.1 cert run.seen.2.2 hit
  exact ⟨M,d,b,F₀,Y,⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,run.names,
    run.seen.1,⟨run.seen.2.1,old⟩,(Tokens.book_iff base S).mpr seen⟩,high,path⟩

/-- No list of the past witness requests is needed as input. -/
theorem Active.step_iff (act : Active R ar N D C v) (ht : s ≤ t) (S : V) :
    Open R N (restrict R ar N D (added N v C ht (Tokens.book N m t S))) ↔
    ∃ w, Active R ar N D (C.more le_rfl ht) w ∧ Complete N s v w ∧ hits N t S w := by
  constructor
  · intro op
    obtain ⟨size,⟨tc⟩,_,_⟩ := act
    have tq := bookTest R ar N D m t S
    obtain ⟨w,stage⟩ := start_active (((tc.locked v).more ht).both tq) size op
    refine ⟨w,project ht tc stage,added_coherent stage.2.2.1,?_⟩
    obtain ⟨M,d,b,F₀,Y,rfl,run,_,_⟩ := stage.2.2.1
    exact (Tokens.book_iff run S).mp run.seen.2.2
  rintro ⟨w,next,same,hit⟩
  exact recover ht next same hit

/-- Earlier references can be skipped in a chain of extensions. -/
theorem Complete.trans {u : V} (first : Complete N s u v)
    (second : Complete N t v w) (ht : s ≤ t) :
    Complete N s u w := by
  intro x ok
  have good : Tokens.Legal N t x := ⟨ok.1,ok.2.1,fun i => (ok.2.2 i).trans_le ht⟩
  have eq := (first x ok).1.trans (same_sat ok good v 0)
  exact ⟨(eq.trans (second x good).1).trans (same_sat ok good w 0).symm,
    ((not_congr eq).trans (second x good).2).trans (same_sat ok good w 1).symm⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
