module

public import Cardinals.Triples.RawPick

/-!
# Internal iteration of the growing witness construction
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
variable (tc : Test R ar N D C) (tasks : V → V → V)

structure Progress (f : V → V) : Prop where
  defined : ℒₒᵣ-function₁ f
  available : ∀ i, live tc (a+i) (f i)
  step : ∀ i, preferred tc tasks i (f i) (f (i+1))

theorem iterate (dt : ℒₒᵣ-function₂ tasks) (size : Enough D N) (pos : 0 < a)
    (start : Active R ar N D C v) :
    ∃ f, f 0 = v ∧ Progress tc tasks f := by
  have dg := chooseNext_def tc tasks dt
  let f := Selection.run (chooseNext tc tasks) v
  have df : ℒₒᵣ-function₁ f := Selection.run_def dg v
  have init : f 0 = v := Selection.run_zero dg v
  have advance (i : V) (now : live tc (a+i) (f i)) :
      preferred tc tasks i (f i) (f (i+1)) := by
    have good := (chooseNext_least tc tasks dt i (f i)).1
    have eq : f (i+1) = chooseNext tc tasks i (f i) := Selection.run_succ dg v i
    rw [eq]
    exact good.resolve_right fun bad => bad.2 (preferred_exists tc tasks size pos now)
  have all (i : V) : live tc (a+i) (f i) := by
    refine Descent.induction (P := fun j => live tc (a+j) (f j)) ?_ ?_ ?_ i
    · have := live_def tc
      apply DefinableRel.comp (P := live tc)
      · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
      exact df
    · rw [add_zero,init]
      exact (live_iff tc size le_rfl v).mpr start
    intro j ih
    rw [← add_assoc]
    exact (advance j ih).1.1
  exact ⟨f,init,df,all,fun i => advance i (all i)⟩

variable {tc tasks} {f : V → V}

theorem Progress.meets (p : Progress tc tasks f) (size : Enough D N) (i : V) :
    hits N (a+i+1) (tasks i (f i)) (f (i+1)) ↔
      Open R N (restrict R ar N D (added N (f i)
        (C.more le_rfl (show a ≤ a+i from le_self_add))
        (lt_add_one (a+i)).le (Tokens.book N m (a+i+1) (tasks i (f i))))) := by
  rw [follows_iff tc size (p.available i)]
  exact ⟨fun hit => ⟨_,(p.step i).1,hit⟩,(p.step i).2⟩

/-- Transport the positive answer along an arbitrary internal interval.
We use PA induction, including for intervals of nonstandard length. -/
theorem Progress.stable (p : Progress tc tasks f) (ok : Tokens.Legal N (a+i) x) (k : V) :
    Tokens.sat N (a+i) (f i) ⟪x,0⟫ ↔ Tokens.sat N (a+i) (f (i+k)) ⟪x,0⟫ := by
  refine Descent.induction (P := fun j =>
    Tokens.sat N (a+i) (f i) ⟪x,0⟫ ↔ Tokens.sat N (a+i) (f (i+j)) ⟪x,0⟫) ?_ ?_ ?_ k
  · have := Tokens.sat_def N (a+i)
    have := p.defined
    apply Definable.biconditional
    · apply DefinableRel.comp (P := Tokens.sat N (a+i)) <;> infer_instance
    apply DefinableRel.comp (P := Tokens.sat N (a+i))
    · apply DefinableFunction₁.comp (F := f)
      apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    infer_instance
  · rw [add_zero]
  intro j ih
  rw [← add_assoc]
  have le : a+i ≤ a+(i+j) := add_le_add le_rfl le_self_add
  have good : Tokens.Legal N (a+(i+j)) x :=
    ⟨ok.1,ok.2.1,fun l => (ok.2.2 l).trans_le le⟩
  exact ih.trans ((same_sat ok good _ _).trans
    ((((p.step (i+j)).1.2 x good).1).trans (same_sat ok good _ _).symm))

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
