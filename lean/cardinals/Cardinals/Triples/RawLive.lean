module

public import Cardinals.Triples.RawVary

/-!
# Arithmetic recognition of active reference codes at variable lengths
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

include ar in
theorem attainable_vary (m : V) {test : V → V → V → V → V → Prop}
    (ok : ℒₒᵣ-relation₅ test) : ℒₒᵣ-relation₄ (fun s => attainable R N D m s test) := by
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

variable {R ar N D} {C : Condition V m a} (tc : Test R ar N D C)

def roomAt (t h k v : V) := attainable R N D m t tc.check h k v

theorem roomAt_def : ℒₒᵣ-relation₄ (roomAt tc) :=
  attainable_vary R ar N D m tc.defined

/-- Only t and v vary here. The base history and the compiler bounds
are parameters. The certificate for a trial is an existential witness. -/
def live (t v : V) :=
  a ≤ t ∧ roomAt tc t 0 1 v ∧
    ∀ h k, ∃ w, roomAt tc t h k w ∧ asserts N t v w

theorem live_def : ℒₒᵣ-relation (live tc) := by
  have := roomAt_def tc
  have := asserts_vary N
  unfold live
  apply Definable.and
  · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₄.comp (P := roomAt tc) <;> infer_instance
  apply Definable.all
  apply Definable.all
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel₄.comp (P := roomAt tc) <;> infer_instance
  apply DefinableRel₃.comp (P := asserts N) <;> infer_instance

theorem live_iff (size : Enough D N) {t : V} (ht : a ≤ t) (v : V) :
    live tc t v ↔ Active R ar N D (C.more le_rfl ht) v := by
  have eq (h k w : V) : roomAt tc t h k w ↔
      Tokens.room R N (restrict R ar N D (C.more le_rfl ht)) h k w :=
    attainable_iff R ar N D (C.more le_rfl ht) (tc.more ht) size h k w
  constructor
  · rintro ⟨_,base,all⟩
    refine ⟨size,⟨tc.more ht⟩,(eq _ _ _).mp base,?_⟩
    intro h k
    obtain ⟨w,ok,same⟩ := all h k
    obtain ⟨M,d,b,F₀,Y,rfl,run,high,path⟩ := (eq _ _ _).mp ok
    have keep : (lock N m t v).holds M d b F₀ := (lock_iff run).mpr same
    exact ⟨M,d,b,F₀,Y,⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,run.names,
      run.seen.1,run.seen.2,keep⟩,high,path⟩
  rintro ⟨_,_,base,op⟩
  refine ⟨ht,(eq _ _ _).mpr base,?_⟩
  intro h k
  obtain ⟨M,d,b,F₀,Y,run,high,path⟩ := op h k
  have bare : Realizes R N (restrict R ar N D (C.more le_rfl ht)) M d b F₀ :=
    ⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,run.names,run.seen.1,run.seen.2.1⟩
  exact ⟨_,(eq _ _ _).mpr ⟨M,d,b,F₀,Y,rfl,bare,high,path⟩,(lock_iff bare).mp run.seen.2.2⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
