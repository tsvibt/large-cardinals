module

public import Cardinals.Triples.RawNames

/-!
# Witness extension or uniform exclusion in all sufficiently large old trials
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
variable {t : V} {Q : Condition V m t}

/-- There is one pair of bounds for the exclusion of all candidate
witness arrays, including arrays not occurring in any chosen reference. -/
def Excludes (R : V → V → Prop) (ar : ℒₒᵣ-relation R) (N D v : V)
    (C : Condition V m s) (Q : Condition V m t) :=
  ∃ h k : V, ∀ (A : Trial V) (b : V) (F₀ : Page V) (Y I : V),
    Realizes R N (restrict R ar N D (C.both (lock N m s v))) A D b F₀ →
    h ≤ A.h → Chain A.t A.h (blocks A.h k) F₀.col Y →
    Names A t F₀.col I → (∀ i < s, zget I i = zget F₀.names i) →
    ¬Q.holds A D b ⟨F₀.col,F₀.codes,F₀.entries,I⟩

/-- Conditions may involve many new names at once. A successful
extension is itself active. In the other case there is a uniform
obstruction over the old condition. -/
theorem Active.seek (active : Active R ar N D C v) (ht : s ≤ t)
    (test : Test R ar N D Q) :
    (∃ w, Complete N s v w ∧ Active R ar N D (added N v C ht Q) w) ∨
      Excludes R ar N D v C Q := by
  by_cases op : Open R N (restrict R ar N D (added N v C ht Q))
  · obtain ⟨size,⟨tc⟩,_,_⟩ := active
    obtain ⟨w,next⟩ := start_active (((tc.locked v).more ht).both test) size op
    exact .inl ⟨w,added_coherent next.2.2.1,next⟩
  obtain ⟨h,miss⟩ := not_forall.mp op
  obtain ⟨k,miss⟩ := not_forall.mp miss
  right
  refine ⟨h,k,?_⟩
  intro M b F₀ Y I run high path names same hit
  have old := rename_tail run same
  exact miss ⟨M,D,b,⟨F₀.col,F₀.codes,F₀.entries,I⟩,Y,
    ⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,names,old.1,old.2,hit⟩,high,path⟩

def hits (N t S w : V) := ∀ p ∈ S, Tokens.sat N t w p

def bookTest (R : V → V → Prop) (ar : ℒₒᵣ-relation R) (N D m t S : V) :
    Test R ar N D (Tokens.book N m t S) where
  check _ b T _ I := hits N t S (Tokens.frame D b T I)
  defined := by
    have := Tokens.sat_def N t
    unfold hits Tokens.frame
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
    apply DefinableRel.comp (P := Tokens.sat N t)
    · apply DefinableFunction₂.comp (F := pair)
      · infer_instance
      apply DefinableFunction₂.comp (F := pair)
      · infer_instance
      apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    infer_instance
  correct _ _ _ _ _ _ _ _ _ run := (Tokens.book_iff run S).symm

/-- The input set S codes signed requests on t names. This dichotomy
uses no external arithmetic-recognition hypothesis on the requests.
The exclusion is about actual compiler bits on all enlarged arrays. -/
theorem Active.witnesses (active : Active R ar N D C v) (ht : s ≤ t) (S : V) :
    (∃ w, hits N t S w ∧ Complete N s v w ∧
      Active R ar N D (added N v C ht (Tokens.book N m t S)) w) ∨
    (∃ h k : V, ∀ (A : Trial V) (b : V) (F₀ : Page V) (Y I : V),
      Realizes R N (restrict R ar N D (C.both (lock N m s v))) A D b F₀ →
      h ≤ A.h → Chain A.t A.h (blocks A.h k) F₀.col Y →
      Names A t F₀.col I → (∀ i < s, zget I i = zget F₀.names i) →
      ¬hits N t S (Tokens.frame D b F₀.col I)) := by
  rcases active.seek ht (bookTest R ar N D m t S) with ⟨w,same,next⟩ | ⟨h,k,miss⟩
  · left
    refine ⟨w,?_,same,next⟩
    obtain ⟨M,d,b,F₀,Y,rfl,run,_,_⟩ := next.2.2.1
    exact (Tokens.book_iff run S).mp run.seen.2.2
  right
  refine ⟨h,k,?_⟩
  intro M b F₀ Y I run high path names same hit
  have bare : Realizes R N (freePage m t) M D b ⟨F₀.col,F₀.codes,F₀.entries,I⟩ :=
    ⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,names,trivial⟩
  exact miss M b F₀ Y I run high path names same ((Tokens.book_iff bare S).mpr hit)

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
