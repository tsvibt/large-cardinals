module

public import Cardinals.Triples.RawGrow

/-!
# Arithmetic choice of witnesses for an adaptive sequence of requests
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

variable {R : V → V → Prop} {ar : ℒₒᵣ-relation R} {C : Condition V m a}
variable (tc : Test R ar N D C) (tasks : V → V → V) (dt : ℒₒᵣ-function₂ tasks)

/-- The task may read both the time and the current reference. -/
def preferred (i v w : V) :=
  follows tc i v w ∧
    ((∃ u, follows tc i v u ∧ hits N (a+i+1) (tasks i v) u) →
      hits N (a+i+1) (tasks i v) w)

include dt in
theorem preferred_def : ℒₒᵣ-relation₃ (preferred tc tasks) := by
  have := follows_def tc
  have := hits_vary N
  unfold preferred
  apply Definable.and
  · apply DefinableRel₃.comp (P := follows tc) <;> infer_instance
  apply Definable.imp
  · apply Definable.exs
    apply Definable.and
    · apply DefinableRel₃.comp (P := follows tc) <;> infer_instance
    apply DefinableRel₃.comp (P := hits N)
    · apply DefinableFunction₂.comp (F := (· + ·))
      · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
      infer_instance
    · apply DefinableFunction₂.comp (F := tasks) <;> infer_instance
    infer_instance
  apply DefinableRel₃.comp (P := hits N)
  · apply DefinableFunction₂.comp (F := (· + ·))
    · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    infer_instance
  · apply DefinableFunction₂.comp (F := tasks) <;> infer_instance
  infer_instance

theorem preferred_exists (size : Enough D N) (pos : 0 < a)
    (now : live tc (a+i) v) : ∃ w, preferred tc tasks i v w := by
  by_cases ex : ∃ u, follows tc i v u ∧ hits N (a+i+1) (tasks i v) u
  · obtain ⟨u,next,hit⟩ := ex
    exact ⟨u,next,fun _ => hit⟩
  obtain ⟨u,next⟩ := follows_exists tc size pos now
  exact ⟨u,next,fun h => (ex h).elim⟩

def admissible (i v w : V) :=
  preferred tc tasks i v w ∨ (w = 0 ∧ ¬∃ u, preferred tc tasks i v u)

include dt in
theorem admissible_def : ℒₒᵣ-relation₃ (admissible tc tasks) := by
  have := preferred_def tc tasks dt
  unfold admissible
  apply Definable.or
  · apply DefinableRel₃.comp (P := preferred tc tasks) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq) <;> infer_instance
  apply Definable.not
  apply Definable.exs
  apply DefinableRel₃.comp (P := preferred tc tasks) <;> infer_instance

def chooseNext (i v : V) := Classical.epsilon (Least (admissible tc tasks i v))

include dt

theorem chooseNext_least (i v : V) : Least (admissible tc tasks i v) (chooseNext tc tasks i v) := by
  have := admissible_def tc tasks dt
  apply Classical.epsilon_spec
  apply least_arith
  · apply DefinableRel₃.comp (P := admissible tc tasks) <;> infer_instance
  by_cases ex : ∃ w, preferred tc tasks i v w
  · obtain ⟨w,ok⟩ := ex
    exact ⟨w,Or.inl ok⟩
  exact ⟨0,Or.inr ⟨rfl,ex⟩⟩

theorem chooseNext_def : ℒₒᵣ-function₂ (chooseNext tc tasks) := by
  have := admissible_def tc tasks dt
  have g : ℒₒᵣ-relation₃[V] (fun w i v => Least (admissible tc tasks i v) w) := by
    unfold Least
    apply Definable.and
    · apply DefinableRel₃.comp (P := admissible tc tasks) <;> infer_instance
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    apply Definable.not
    apply DefinableRel₃.comp (P := admissible tc tasks) <;> infer_instance
  exact g.of_iff (fun v => show v 0 = chooseNext tc tasks (v 1) (v 2) ↔ _ from
    ⟨fun eq => eq.symm ▸ chooseNext_least tc tasks dt (v 1) (v 2),
      fun h => h.unique (chooseNext_least tc tasks dt _ _)⟩)

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
