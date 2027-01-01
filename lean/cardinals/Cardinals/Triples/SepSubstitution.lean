module

public import Cardinals.Triples.SepVariables

/-!
# Bounded substitution for arbitrary internal formulas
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
variable {t : V}

/-- Free slots may differ if the input is a semisentence. Both the
source and the result of substitution must fit the truth budget. -/
theorem Truth.substitute (truth : Truth N E S Dom)
    (h : Inst n m w I J) (ok : Compatible n m I J c)
    (vec : IsSemitermVec ℒₛₑₜ n m w) (sf : IsSemiformula ℒₛₑₜ n c)
    (a : c+n ≤ N) (b : subst ℒₛₑₜ w c+m ≤ N) :
    S (subst ℒₛₑₜ w c) m J ↔ S c n I := by
  let Q := fun q : V => ∀ n m w I J, Inst n m w I J → Compatible n m I J q →
    IsSemitermVec ℒₛₑₜ n m w → IsSemiformula ℒₛₑₜ n q → q+n ≤ N → subst ℒₛₑₜ w q+m ≤ N →
    (S (subst ℒₛₑₜ w q) m J ↔ S q n I)
  have dp : ℒₒᵣ-predicate Q := by
    have := truth.defined
    have := inst_def (V := V)
    have := compat_def (V := V)
    have := sf_def (M := V) ℒₛₑₜ
    have : ℒₒᵣ-relation₃[V] (IsSemitermVec ℒₛₑₜ) :=
      FFL.FirstOrder.Defined.to_definable ⟨(IsSemitermVec.defined (L := ℒₛₑₜ) (V := V)).defined.2⟩
    have : ℒₒᵣ-function₂[V] (subst ℒₛₑₜ) :=
      FFL.FirstOrder.Defined.to_definable ⟨(subst.defined (L := ℒₛₑₜ) (V := V)).df⟩
    unfold Q
    iterate 5 apply Definable.all
    apply Definable.imp
    · apply DefinableRel₅.comp (P := Inst) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel₅.comp (P := Compatible) <;> infer_instance
    definability
  refine Selection.strong dp ?_ c n m w I J h ok vec sf a b
  intro q ih n m w I J sub comp hw hq d b
  rcases IsSemiformula.case_iff.mp hq with
    (⟨k,r,v,hr,hv,rfl⟩ | ⟨k,r,v,hr,hv,rfl⟩ | rfl | rfl |
     ⟨u,v,hu,hv,rfl⟩ | ⟨u,v,hu,hv,rfl⟩ | ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩)
  · have old : Free n m I J ∨ termShiftVec ℒₛₑₜ k v = v := by
      refine comp.imp_right fun cl => ?_
      have eq := cl.shift_eq
      rw [shift_rel hr hv.isUTerm,qqRel_inj] at eq
      exact eq.2.2
    have h0 : (0 : V) < k := by rw [(Selection.Names.rels hr).1]; simp
    have h1 : (1 : V) < k := by rw [(Selection.Names.rels hr).1]; simp
    rw [substs_rel hr hv.isUTerm] at b ⊢
    rw [truth.rel _ _ _ _ _ hr (hw.termSubstVec hv) b,truth.rel _ _ _ _ _ hr hv d,
      sub.on_arg hv h0 old,sub.on_arg hv h1 old]
  · have old : Free n m I J ∨ termShiftVec ℒₛₑₜ k v = v := by
      refine comp.imp_right fun cl => ?_
      have eq := cl.shift_eq
      rw [shift_nrel hr hv.isUTerm,qqNRel_inj] at eq
      exact eq.2.2
    have h0 : (0 : V) < k := by rw [(Selection.Names.rels hr).1]; simp
    have h1 : (1 : V) < k := by rw [(Selection.Names.rels hr).1]; simp
    rw [substs_nrel hr hv.isUTerm] at b ⊢
    rw [truth.nrel _ _ _ _ _ hr (hw.termSubstVec hv) b,truth.nrel _ _ _ _ _ hr hv d,
      sub.on_arg hv h0 old,sub.on_arg hv h1 old]
  · rw [substs_verum] at b ⊢
    exact iff_of_true (truth.top _ _ b) (truth.top _ _ d)
  · rw [substs_falsum] at b ⊢
    exact iff_of_false (truth.bot _ _ b) (truth.bot _ _ d)
  · have both := comp.imp_right (Language.IsSemisentence.and_iff.mp)
    rw [substs_and hu.isUFormula hv.isUFormula] at b ⊢
    rw [truth.conj _ _ _ _ b (hu.subst hw) (hv.subst hw),truth.conj _ _ _ _ d hu hv]
    exact and_congr
      (ih u (by simp) _ _ _ _ _ sub (both.imp_right And.left) hw hu
        (subBudget d (by simp)) (subBudget b (by simp)))
      (ih v (by simp) _ _ _ _ _ sub (both.imp_right And.right) hw hv
        (subBudget d (by simp)) (subBudget b (by simp)))
  · have both := comp.imp_right (Language.IsSemisentence.or_iff.mp)
    rw [substs_or hu.isUFormula hv.isUFormula] at b ⊢
    rw [truth.disj _ _ _ _ b (hu.subst hw) (hv.subst hw),truth.disj _ _ _ _ d hu hv]
    exact or_congr
      (ih u (by simp) _ _ _ _ _ sub (both.imp_right And.left) hw hu
        (subBudget d (by simp)) (subBudget b (by simp)))
      (ih v (by simp) _ _ _ _ _ sub (both.imp_right And.right) hw hv
        (subBudget d (by simp)) (subBudget b (by simp)))
  · rw [substs_all hu.isUFormula] at b ⊢
    rw [truth.all _ _ _ b (hu.subst hw.qVec),truth.all _ _ _ d hu]
    refine forall_congr' fun x => forall_congr' fun _ => ?_
    exact ih u (by simp) _ _ _ _ _ (sub.lift hw x)
      (comp.imp (fun h => h.lift x) Language.IsSemisentence.all_iff.mp)
      hw.qVec hu (bindBudget d (by simp)) (bindBudget b (by simp))
  · rw [substs_ex hu.isUFormula] at b ⊢
    rw [truth.exs _ _ _ b (hu.subst hw.qVec),truth.exs _ _ _ d hu]
    refine exists_congr fun x => and_congr Iff.rfl ?_
    exact ih u (by simp) _ _ _ _ _ (sub.lift hw x)
      (comp.imp (fun h => h.lift x) Language.IsSemisentence.exs_iff.mp)
      hw.qVec hu (bindBudget d (by simp)) (bindBudget b (by simp))

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
