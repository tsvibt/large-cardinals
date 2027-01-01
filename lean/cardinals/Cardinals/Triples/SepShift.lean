module

public import Cardinals.Triples.SepMove
public import Cardinals.Triples.SepSubstitution

/-!
# Free-variable shift by induction on internal codes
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

variable {Dom : V → Prop}
variable {E : V → V → Prop} {S : V → V → V → Prop} {J : V}

theorem Truth.move (truth : Truth N E S Dom)
    (h : Move n I J) (sf : IsSemiformula ℒₛₑₜ n c)
    (a : c+n ≤ N) (b : Bootstrapping.shift ℒₛₑₜ c+n ≤ N) :
    S (Bootstrapping.shift ℒₛₑₜ c) n J ↔ S c n I := by
  let Q := fun q : V => ∀ n I J, Move n I J →
    IsSemiformula ℒₛₑₜ n q → q+n ≤ N → Bootstrapping.shift ℒₛₑₜ q+n ≤ N →
    (S (Bootstrapping.shift ℒₛₑₜ q) n J ↔ S q n I)
  have dp : ℒₒᵣ-predicate Q := by
    have := truth.defined
    have := move_def (V := V)
    have := sf_def (M := V) ℒₛₑₜ
    have : ℒₒᵣ-function₁[V] (Bootstrapping.shift ℒₛₑₜ) :=
      FFL.FirstOrder.Defined.to_definable ⟨(Bootstrapping.shift.defined (L := ℒₛₑₜ) (V := V)).df⟩
    unfold Q
    definability
  refine Selection.strong dp ?_ c n I J h sf a b
  intro q ih n I J mv hq d b
  rcases IsSemiformula.case_iff.mp hq with
    (⟨k,r,v,hr,hv,rfl⟩ | ⟨k,r,v,hr,hv,rfl⟩ | rfl | rfl |
     ⟨u,v,hu,hv,rfl⟩ | ⟨u,v,hu,hv,rfl⟩ | ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩)
  · have h0 : (0 : V) < k := by rw [(Selection.Names.rels hr).1]; simp
    have h1 : (1 : V) < k := by rw [(Selection.Names.rels hr).1]; simp
    rw [shift_rel hr hv.isUTerm] at b ⊢
    rw [truth.rel _ _ _ _ _ hr hv.termShiftVec b,truth.rel _ _ _ _ _ hr hv d,
      mv.on_arg hv h0,mv.on_arg hv h1]
  · have h0 : (0 : V) < k := by rw [(Selection.Names.rels hr).1]; simp
    have h1 : (1 : V) < k := by rw [(Selection.Names.rels hr).1]; simp
    rw [shift_nrel hr hv.isUTerm] at b ⊢
    rw [truth.nrel _ _ _ _ _ hr hv.termShiftVec b,truth.nrel _ _ _ _ _ hr hv d,
      mv.on_arg hv h0,mv.on_arg hv h1]
  · rw [shift_verum] at b ⊢
    exact iff_of_true (truth.top _ _ b) (truth.top _ _ d)
  · rw [shift_falsum] at b ⊢
    exact iff_of_false (truth.bot _ _ b) (truth.bot _ _ d)
  · rw [shift_and hu.isUFormula hv.isUFormula] at b ⊢
    rw [truth.conj _ _ _ _ b hu.shift hv.shift,truth.conj _ _ _ _ d hu hv]
    exact and_congr
      (ih u (by simp) _ _ _ mv hu
        (subBudget d (by simp)) (subBudget b (by simp)))
      (ih v (by simp) _ _ _ mv hv
        (subBudget d (by simp)) (subBudget b (by simp)))
  · rw [shift_or hu.isUFormula hv.isUFormula] at b ⊢
    rw [truth.disj _ _ _ _ b hu.shift hv.shift,truth.disj _ _ _ _ d hu hv]
    exact or_congr
      (ih u (by simp) _ _ _ mv hu
        (subBudget d (by simp)) (subBudget b (by simp)))
      (ih v (by simp) _ _ _ mv hv
        (subBudget d (by simp)) (subBudget b (by simp)))
  · rw [shift_all hu.isUFormula] at b ⊢
    rw [truth.all _ _ _ b hu.shift,truth.all _ _ _ d hu]
    refine forall_congr' fun x => forall_congr' fun _ => ?_
    exact ih u (by simp) _ _ _ (mv.lift x) hu (bindBudget d (by simp)) (bindBudget b (by simp))
  · rw [shift_exs hu.isUFormula] at b ⊢
    rw [truth.exs _ _ _ b hu.shift,truth.exs _ _ _ d hu]
    refine exists_congr fun x => and_congr Iff.rfl ?_
    exact ih u (by simp) _ _ _ (mv.lift x) hu (bindBudget d (by simp)) (bindBudget b (by simp))

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
