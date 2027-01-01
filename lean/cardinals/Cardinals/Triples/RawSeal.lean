module

public import Cardinals.Triples.RawComplete
public import Cardinals.Triples.NamedCommands

/-!
# Keeping all decisions as the supply of names grows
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
variable {A : Trial V} {F₀ : Page V}

/-- Retain the signed assertions, which transport along every shift.
The reverse implications will follow from exclusion with enough room. -/
def lock (N m s v : V) : Condition V m s where
  holds A D b F₀ := ∀ x, ∀ ok : Tokens.Legal N s x,
    (Tokens.sat N s v ⟪x,0⟫ → (Tokens.demand m ok 0).holds A D b F₀) ∧
    (¬Tokens.sat N s v ⟪x,0⟫ → (Tokens.demand m ok 1).holds A D b F₀)
  carry go hit x ok :=
    ⟨fun yes => (Tokens.demand m ok 0).carry go ((hit x ok).1 yes),
     fun no => (Tokens.demand m ok 1).carry go ((hit x ok).2 no)⟩

def matchesAt (N D s v b T I : V) :=
  ∀ x, Tokens.Legal N s x →
    (Tokens.sat N s v ⟪x,0⟫ → Tokens.sat N s (Tokens.frame D b T I) ⟪x,0⟫) ∧
    (¬Tokens.sat N s v ⟪x,0⟫ → Tokens.sat N s (Tokens.frame D b T I) ⟪x,1⟫)

theorem matchesAt_def (N D s v : V) : ℒₒᵣ-relation₃ (matchesAt N D s v) := by
  have := Tokens.sat_def N s
  have := Tokens.legal_def N s
  have fr : ℒₒᵣ-function₄[V] Tokens.frame := by
    unfold Tokens.frame
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  unfold matchesAt
  apply Definable.all
  apply Definable.imp
  · apply DefinablePred.comp (P := Tokens.Legal N s); infer_instance
  apply Definable.and
  · apply Definable.imp
    · apply DefinableRel.comp (P := Tokens.sat N s)
      · infer_instance
      apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    apply DefinableRel.comp (P := Tokens.sat N s)
    · apply DefinableFunction₄.comp (F := Tokens.frame) <;> infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply Definable.imp
  · apply Definable.not
    apply DefinableRel.comp (P := Tokens.sat N s)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply DefinableRel.comp (P := Tokens.sat N s)
  · apply DefinableFunction₄.comp (F := Tokens.frame) <;> infer_instance
  apply DefinableFunction₂.comp (F := pair) <;> infer_instance

theorem lock_iff (run : Realizes R N C A D b F₀) :
    (lock N m s v).holds A D b F₀ ↔ matchesAt N D s v b F₀.col F₀.names := by
  change (∀ x, ∀ ok : Tokens.Legal N s x, _ ∧ _) ↔ _
  unfold matchesAt
  apply forall_congr'
  intro x
  apply forall_congr'
  intro ok
  rw [Tokens.tag_iff run ok 0,Tokens.tag_iff run ok 1]

def Test.locked (Q : Test R ar N D C) (v : V) : Test R ar N D (C.both (lock N m s v)) where
  check o b T X I := Q.check o b T X I ∧ matchesAt N D s v b T I
  defined := by
    have := Q.defined
    have := matchesAt_def N D s v
    apply Definable.and
    · apply DefinableRel₅.comp (P := Q.check) <;> infer_instance
    apply DefinableRel₃.comp (P := matchesAt N D s v) <;> infer_instance
  correct := by
    intro o t hb hi b T G E I run
    exact and_congr (Q.correct o t hb hi b T G E I run) (lock_iff run).symm

/-- Make every answer persistent in a single extension, with an arithmetic
test that can be used again after adding more names. -/
theorem lock_open (Q : Test R ar N D C) (size : Enough D N)
    (op : Open R N (restrict R ar N D C)) :
    ∃ v, Tokens.room R N (restrict R ar N D C) 0 1 v ∧
      Open R N (restrict R ar N D (C.both (lock N m s v))) := by
  obtain ⟨v,base,all⟩ := complete (tested_room R ar N D C Q size) op
    (D := D) (fun _ _ _ _ run => run.seen.1.1)
  refine ⟨v,base,?_⟩
  intro h k
  obtain ⟨M,b,F₀,Y,run,high,path,same⟩ := all h k
  have remember : (lock N m s v).holds M D b F₀ :=
    (lock_iff run).mpr fun x ok => ⟨(same x ok).1.mp,(same x ok).2.mp⟩
  have choice : Possible R N (restrict R ar N D (C.both (lock N m s v))) h (k+1) :=
    ⟨M,D,b,F₀,Y,⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,run.names,
      run.seen.1,run.seen.2,remember⟩,high,path⟩
  exact choice.shrink le_rfl (lt_add_one k).le

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
