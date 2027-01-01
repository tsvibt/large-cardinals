module

public import Cardinals.Triples.NumOrder
public import Cardinals.Triples.NumTarget

/-!
# A definable copy of every source numeral, including beyond the reserved segment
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

namespace Profile.Bottom

variable {P : V → Prop} {M : V} {S : V → V → V → Prop}
open FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection
variable (A : ArithmeticModel N s a P S)

def ChoiceAt (P : V → Prop) (i x y : V) :=
  (Tagged P x → Hop P y x) ∧ (Hop P (i+1) x → y = i+1)

def advanceBy (P : V → Prop) (i x : V) := Classical.epsilon (Least (ChoiceAt P i x))

def address (P : V → Prop) := Selection.run (advanceBy P) 0

namespace ArithmeticModel

include A

theorem choice_def : ℒₒᵣ-relation₃ (ChoiceAt P) := by
  have := A.system.arithmetic
  unfold ChoiceAt Tagged Hop
  definability

theorem pick (i x : V) : Least (ChoiceAt P i x) (advanceBy P i x) := by
  apply Classical.epsilon_spec
  apply least_arith
  · have := A.choice_def
    apply DefinableRel₃.comp (P := ChoiceAt P) <;> infer_instance
  by_cases h : Hop P (i+1) x
  · exact ⟨i+1,fun _ => h,fun _ => rfl⟩
  by_cases t : Tagged P x
  · obtain ⟨y,step⟩ := t
    exact ⟨y,fun _ => step,fun e => (h e).elim⟩
  exact ⟨0,fun e => (t e).elim,fun e => (h e).elim⟩

theorem advance_def : ℒₒᵣ-function₂ (advanceBy P) := by
  have := A.choice_def
  have g : ℒₒᵣ-relation₃[V] (fun y i x => Least (ChoiceAt P i x) y) := by
    unfold Least
    definability
  exact g.of_iff (fun v => show v 0 = advanceBy P (v 1) (v 2) ↔ _ from
    ⟨fun eq => eq.symm ▸ A.pick (v 1) (v 2),fun h => h.unique (A.pick _ _)⟩)

theorem address_def : ℒₒᵣ-function₁ (address P) := Selection.run_def A.advance_def 0

theorem first : address P 0 = 0 := Selection.run_zero A.advance_def _

theorem agreed (h : i ≤ s) : address P i = i := by
  have := A.address_def
  refine Descent.induction (P := fun j => j ≤ s → address P j = j)
    (by definability) (fun _ => A.first) ?_ i h
  intro j prev hj
  change Selection.run (advanceBy P) 0 (j+1) = j+1
  rw [Selection.run_succ A.advance_def]
  apply (A.pick _ _).1.2
  change Hop P (j+1) (address P j)
  rw [prev ((lt_add_one j).le.trans hj)]
  exact A.consecutive hj

theorem located (i : V) : interp P 1 (address P i) a := by
  have := A.address_def
  have := A.model.arithmetic
  refine Descent.induction (P := fun j => interp P 1 (address P j) a)
    (by definability) (by rw [A.first]; exact A.system.base) ?_ i
  intro j ih
  apply A.system.advance ih
  rw [address,Selection.run_succ A.advance_def]
  exact (A.pick _ _).1.1 (((A.system.row _).mp ih).1)

theorem link (i : V) : Hop P (address P (i+1)) (address P i) := by
  rw [address,Selection.run_succ A.advance_def]
  exact (A.pick _ _).1.1 (((A.system.row _).mp (A.located i)).1)

theorem marked (i : V) : Tagged P (address P i) ∧ Good (interp P 1) (address P i) := (A.system.row _).mp (A.located i)

end ArithmeticModel

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
