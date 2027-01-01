module

public import Cardinals.Triples.InnerGuard

/-!
# A single bounded satisfaction predicate for the smaller quotient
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

variable {P : V → Prop} {J : V} {K : Templates V}

/-- The extra bound slot is accounted for in both coordinates of the table. -/
abbrev InnerTable (K : Templates V) (N T : V) :=
  K.restricted.Built (N+1) (N+1+1) T

namespace InnerTable

theorem room (h : c+n ≤ N) : c+(n+1) ≤ N+1 := by
  rw [← add_assoc]
  exact add_le_add h le_rfl

theorem form (tab : InnerTable K N T) (sf : IsSemiformula ℒₛₑₜ n c) (h : c+n ≤ N) :
    IsSemiformula ℒₛₑₜ (n+1) (lookup T c (n+1)) :=
  tab.preserves (fun hr m v => (K.atom_reads hr m v).1) K.guard_ok
    (raiseForm sf le_self_add) (room h)

theorem cost (T : V) (h : c+n ≤ N) (big : T+(N+1) ≤ B) :
    lookup T c (n+1)+(n+1) ≤ B := (bound_lookup T (room h)).trans big

theorem read (tab : InnerTable K N T) (sat : Compositional B P) (big : T+(N+1) ≤ B)
    (mark : Marked a n I J) (sf : IsSemiformula ℒₛₑₜ n c) (h : c+n ≤ N) :
    innerSat T P a c n I ↔ P ⟪lookup T c (n+1),n+1,J⟫ :=
  inner_at sat mark (tab.form sf h) (cost T h big)

theorem truth (tab : InnerTable K N T) (sat : Compositional B P)
    (big : T+(N+1) ≤ B) (a : V) :
    Truth N (interp P 1) (innerSat T P a) (Inside P a) := by
  have code {c n : V} (sf : IsSemiformula ℒₛₑₜ n c) (h : c+n ≤ N) :
      lookup T c (n+1) = K.restricted.step T c (n+1) :=
    tab.at_code (raiseForm sf le_self_add) (room h)
  refine ⟨inner_def T a sat.defined,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k r n v I hr hv h
    obtain ⟨J,mark⟩ := marked_exists a n I
    have sf := IsSemiformula.rel.mpr ⟨hr,hv⟩
    have b := cost T h big
    rw [tab.read sat big mark sf h]
    rw [code sf h,TemplateOps.step_rel] at b ⊢
    have e := (Selection.Names.rels hr).1
    rw [mark.1.term (hv.nth (show (0 : V) < k by rw [e]; simp)),
        mark.1.term (hv.nth (show (1 : V) < k by rw [e]; simp))]
    exact (K.atom_reads hr _ v).2 _ _ sat b J
  · intro k r n v I hr hv h
    obtain ⟨J,mark⟩ := marked_exists a n I
    have sf := IsSemiformula.nrel.mpr ⟨hr,hv⟩
    have b := cost T h big
    rw [tab.read sat big mark sf h]
    rw [code sf h,TemplateOps.step_nrel] at b ⊢
    have e := (Selection.Names.rels hr).1
    rw [mark.1.term (hv.nth (show (0 : V) < k by rw [e]; simp)),
        mark.1.term (hv.nth (show (1 : V) < k by rw [e]; simp))]
    exact (K.atom_reads hr _ v).negative.2 _ _ sat b J
  · intro n I h
    obtain ⟨J,mark⟩ := marked_exists a n I
    have b := cost T h big
    rw [tab.read sat big mark (by simp) h]
    rw [code (by simp) h,TemplateOps.step_top] at b ⊢
    exact sat.booleans.top _ _ b
  · intro n I h
    obtain ⟨J,mark⟩ := marked_exists a n I
    have b := cost T h big
    rw [tab.read sat big mark (by simp) h]
    rw [code (by simp) h,TemplateOps.step_bot] at b ⊢
    exact sat.booleans.bot _ _ b
  · intro u v n I h hu hv
    obtain ⟨J,mark⟩ := marked_exists a n I
    have b := cost T h big
    have sf := IsSemiformula.and.mpr ⟨hu,hv⟩
    rw [tab.read sat big mark sf h,tab.read sat big mark hu (subBudget h (by simp)),
      tab.read sat big mark hv (subBudget h (by simp))]
    rw [code sf h,TemplateOps.step_and] at b ⊢
    exact sat.booleans.conj _ _ _ _ b (tab.form hu (subBudget h (by simp)))
      (tab.form hv (subBudget h (by simp)))
  · intro u v n I h hu hv
    obtain ⟨J,mark⟩ := marked_exists a n I
    have b := cost T h big
    have sf := IsSemiformula.or.mpr ⟨hu,hv⟩
    rw [tab.read sat big mark sf h,tab.read sat big mark hu (subBudget h (by simp)),
      tab.read sat big mark hv (subBudget h (by simp))]
    rw [code sf h,TemplateOps.step_or] at b ⊢
    exact sat.booleans.disj _ _ _ _ b (tab.form hu (subBudget h (by simp)))
      (tab.form hv (subBudget h (by simp)))
  · intro u n I h hu
    obtain ⟨J,mark⟩ := marked_exists a n I
    have b := cost T h big
    have sub : u+(n+1) ≤ N := bindBudget h (by simp)
    rw [tab.read sat big mark (IsSemiformula.all.mpr hu) h]
    rw [code (IsSemiformula.all.mpr hu) h,TemplateOps.step_all] at b ⊢
    rw [K.restricted_all sat mark (tab.form hu sub) b]
    exact forall_congr' fun x => forall_congr' fun _ => (tab.read sat big (mark.push x) hu sub).symm
  intro u n I h hu
  obtain ⟨J,mark⟩ := marked_exists a n I
  have b := cost T h big
  have sub : u+(n+1) ≤ N := bindBudget h (by simp)
  rw [tab.read sat big mark (IsSemiformula.exs.mpr hu) h]
  rw [code (IsSemiformula.exs.mpr hu) h,TemplateOps.step_ex] at b ⊢
  rw [K.restricted_ex sat mark (tab.form hu sub) b]
  exact exists_congr fun x => and_congr Iff.rfl (tab.read sat big (mark.push x) hu sub).symm

end InnerTable

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
