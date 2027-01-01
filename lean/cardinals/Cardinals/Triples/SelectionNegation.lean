module

public import Cardinals.Triples.SelectionLogic

/-!
# Complementation at every internal formula

Induction on the code quantifies over depths and admissible environments
together, so a quantifier may change both before applying the hypothesis.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection.Logic
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {L : Language} [L.Encodable] [L.LORDefinable]
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem complement (A : Logic L M) {n e p : M} (he : A.ok n e) (hp : IsSemiformula L n p) :
    A.sat e (neg L p) ↔ ¬A.sat e p := by
  let P := fun q : M => ∀ m d, A.ok m d → IsSemiformula L m q →
    (A.sat d (neg L q) ↔ ¬A.sat d q)
  have dp : ℒₒᵣ-predicate P := by
    have := A.okDef
    have := A.satDef
    have := sf_def (M := M) L
    have dn : ℒₒᵣ-function₁[M] (neg L) :=
      FFL.FirstOrder.Defined.to_definable ⟨(neg.defined (L := L) (V := M)).df⟩
    unfold P
    apply Definable.all
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := A.ok) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel.comp (P := IsSemiformula L) <;> infer_instance
    apply Definable.biconditional
    · apply DefinableRel.comp (P := A.sat)
      · infer_instance
      · apply DefinableFunction₁.comp (F := neg L)
        infer_instance
    · apply Definable.not
      apply DefinableRel.comp (P := A.sat) <;> infer_instance
  refine Selection.strong dp ?_ p n e he hp
  intro q ih m d hd hq
  rcases IsSemiformula.case_iff.mp hq with
    (⟨k,R,v,hr,hv,rfl⟩ | ⟨k,R,v,hr,hv,rfl⟩ | rfl | rfl |
     ⟨u,v,hu,hv,rfl⟩ | ⟨u,v,hu,hv,rfl⟩ | ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩)
  · rw [neg_rel hr hv.isUTerm]
    exact A.atom hd hr hv
  · rw [neg_nrel hr hv.isUTerm, A.atom hd hr hv, not_not]
  · rw [neg_verum]
    exact iff_of_false (A.falsum hd) (not_not.mpr (A.verum hd))
  · rw [neg_falsum]
    exact iff_of_true (A.verum hd) (A.falsum hd)
  · rw [neg_and hu.isUFormula hv.isUFormula, A.disj hd hu.neg hv.neg, A.conj hd hu hv,
      ih u (by simp) m d hd hu, ih v (by simp) m d hd hv, not_and_or]
  · rw [neg_or hu.isUFormula hv.isUFormula, A.conj hd hu.neg hv.neg, A.disj hd hu hv,
      ih u (by simp) m d hd hu, ih v (by simp) m d hd hv, not_or]
  · rw [neg_all hu.isUFormula, A.ex hd hu.neg, A.univ hd hu, not_forall]
    apply exists_congr
    intro x
    rw [not_imp]
    exact and_congr_right (fun hx => ih u (by simp) _ _ (A.extend hd hx) hu)
  · rw [neg_ex hu.isUFormula, A.univ hd hu.neg, A.ex hd hu, not_exists]
    apply forall_congr'
    intro x
    rw [not_and]
    exact forall_congr' (fun hx => ih u (by simp) _ _ (A.extend hd hx) hu)

end Cardinals.Triples.Selection.Logic
end
