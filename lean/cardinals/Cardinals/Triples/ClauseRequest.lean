module

public import Cardinals.Triples.ClauseExtract

/-!
# Schedule an actual instance at the next address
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

/-- r codes the body u, the outer arity n, the address array I and
the requested sign z. The current name count is the new address. -/
def askAt (u n I z s : V) : V :=
  insert ⟪⟪u,n+1,prepend s I⟫,z⟫ (∅ : V)

def instanceTask (a r i _v : V) :=
  askAt (π₁ r) (π₁ (π₂ r)) (π₁ (π₂ (π₂ r))) (π₂ (π₂ (π₂ r))) (a+i)

theorem instanceTask_def (a : V) : ℒₒᵣ-function₃ (instanceTask a) := by
  have : ℒₒᵣ-function₂[V] insert := FFL.FirstOrder.Defined.to_definable ⟨insert_defined.df⟩
  unfold instanceTask askAt
  apply DefinableFunction₂.comp (F := insert)
  · apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₂.comp (F := pair)
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      apply DefinableFunction₂.comp (F := pair)
      · apply DefinableFunction₂.comp (F := (· + ·))
        · apply DefinableFunction₁.comp (F := pi₁)
          apply DefinableFunction₁.comp (F := pi₂); infer_instance
        infer_instance
      apply DefinableFunction₂.comp (F := prepend)
      · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
      apply DefinableFunction₁.comp (F := pi₁)
      iterate 2 apply DefinableFunction₁.comp (F := pi₂)
      infer_instance
    iterate 3 apply DefinableFunction₁.comp (F := pi₂)
    infer_instance
  infer_instance

theorem instanceTask_at (a u n I z l v : V) :
    schedule (instanceTask a) ⟪⟪u,n,I,z⟫,l⟫ v =
      askAt u n I z (a+⟪⟪u,n,I,z⟫,l⟫) := by
  simp only [schedule,instanceTask,pi₁_pair,pi₂_pair]

theorem ask_chosen {P : V → Prop} (ans : Agreed N (s+1) P (askAt u n I z s)) :
    Chosen P z u (n+1) (prepend s I) := by
  have ok := ans ⟪⟪u,n+1,prepend s I⟫,z⟫ (by simp [askAt])
  simpa only [pi₁_pair,pi₂_pair,Chosen] using ok.2

variable {R : V → V → Prop} {ar : ℒₒᵣ-relation R} {A : Trial V}
    {C : Condition V m s} {F₀ : Page V}

/-- Appending the image witness uses the old addresses literally. -/
theorem realize_request (run : Realizes R N C A D b F₀)
    (body : fitsAt N u (n+1)) (lo : Below s I) (read : Aligned D n I F₀.names q)
    (hx : usable A F₀.col x) (hit : bitAt b (slot z) ⟪u,n+1,F₀.col,⟪q,x⟫⟫) :
    ∃ J, Names A (s+1) F₀.col J ∧ (∀ i < s, zget J i = zget F₀.names i) ∧
      hits N (s+1) (askAt u n I z s) (Tokens.frame D b F₀.col J) := by
  obtain ⟨J,same,last⟩ := append_value F₀.names s x
  refine ⟨J,?_,same,?_⟩
  · intro i hi
    rcases (lt_succ_iff_le.mp hi).lt_or_eq with lt | rfl
    · rw [same _ lt]
      exact run.names i lt
    rwa [last]
  intro p hp
  have eq : p = ⟪⟪u,n+1,prepend s I⟫,z⟫ := by simpa [askAt] using hp
  rw [eq]
  have low := (lo.enlarge (lt_add_one s).le).cons (lt_add_one s)
  have align := (read.copy lo same).cons s
  rw [last] at align
  exact (on_tuple body low align b F₀.col z).mpr hit

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
