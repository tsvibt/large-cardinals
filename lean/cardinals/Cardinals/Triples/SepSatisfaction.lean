module

public import Cardinals.Triples.SepTruth

/-!
# Truth for all internal formulas through the chosen bound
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

namespace Profile.Matrix



variable {K : Templates V} {P : V → Prop}

theorem Templates.Built.truth (tab : K.Built N (N+1) T)
    (sat : Compositional B P) (budget : T+N ≤ B) :
    Truth N (interp P 1) (evalAt T P) := by
  have cost {c n : V} (bd : c+n ≤ N) : lookup T c n+n ≤ B := (bound_lookup T bd).trans budget
  refine ⟨eval_def _ sat.defined,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k r n v I hr hv h
    have b := cost h
    unfold evalAt
    rw [tab.at_code (IsSemiformula.rel.mpr ⟨hr,hv⟩) h,TemplateOps.step_rel] at b ⊢
    exact (K.atom_reads hr n v).2 _ _ sat b I
  · intro k r n v I hr hv h
    have b := cost h
    unfold evalAt
    rw [tab.at_code (IsSemiformula.nrel.mpr ⟨hr,hv⟩) h,TemplateOps.step_nrel] at b ⊢
    exact (K.atom_reads hr n v).negative.2 _ _ sat b I
  · intro n I h
    have b := cost h
    unfold evalAt
    rw [tab.at_code (by simp) h,TemplateOps.step_top] at b ⊢
    exact sat.booleans.top _ _ b
  · intro n I h
    have b := cost h
    unfold evalAt
    rw [tab.at_code (by simp) h,TemplateOps.step_bot] at b ⊢
    exact sat.booleans.bot _ _ b
  · intro u v n I h hu hv
    have b := cost h
    unfold evalAt
    rw [tab.at_code (IsSemiformula.and.mpr ⟨hu,hv⟩) h,TemplateOps.step_and] at b ⊢
    exact sat.booleans.conj _ _ _ _ b (tab.form hu (subBudget h (by simp)))
      (tab.form hv (subBudget h (by simp)))
  · intro u v n I h hu hv
    have b := cost h
    unfold evalAt
    rw [tab.at_code (IsSemiformula.or.mpr ⟨hu,hv⟩) h,TemplateOps.step_or] at b ⊢
    exact sat.booleans.disj _ _ _ _ b (tab.form hu (subBudget h (by simp)))
      (tab.form hv (subBudget h (by simp)))
  · intro u n I h hu
    have b := cost h
    unfold evalAt
    rw [tab.at_code (by simpa using hu) h,TemplateOps.step_all] at b ⊢
    exact K.read_all sat (tab.form hu (bindBudget h (by simp))) b I
  intro u n I h hu
  have b := cost h
  unfold evalAt
  rw [tab.at_code (by simpa using hu) h,TemplateOps.step_ex] at b ⊢
  exact K.read_ex sat (tab.form hu (bindBudget h (by simp))) b I

theorem Templates.Built.cuts (tab : K.Built N (N+1) T) (sep : Separation (T+N) P)
    (sf : IsSemiformula ℒₛₑₜ 1 c) (bd : c+1 ≤ N) (I : V) :
    Cuts (interp P 1) (fun i => evalAt T P c 1 (prepend i I)) := by
  intro x
  obtain ⟨y,_,hy⟩ := sep _ (le_self_add.trans (bound_lookup T bd)) (tab.form sf bd) x I 0
  exact ⟨y,hy⟩

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
