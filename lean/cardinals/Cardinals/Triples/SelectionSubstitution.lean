module

public import Cardinals.Triples.SelectionLogic

/-!
# Substitution at every internal formula

The relation R associates a substitution vector with a source and a target
environment. Its only semantic obligations concern atomic relations and
extension by the same named argument under a binder. Induction in PA uses
the arithmetic definition of R and covers nonstandard formula codes.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection.Logic
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {L : Language} [L.Encodable] [L.LORDefinable]
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem subst_iff (A : Logic L M) {R : M → M → M → M → M → Prop} (d : ℒₒᵣ-relation₅ R)
    (lift : ∀ {n m w e f x}, R n m w e f → A.ok n e → A.ok m f → IsSemitermVec L n m w →
      A.name x → R (n+1) (m+1) (qVec L w) (A.push x e) (A.push x f))
    (atoms : ∀ {n m w e f k r v}, R n m w e f → A.ok n e → A.ok m f → IsSemitermVec L n m w →
      L.IsRel k r → IsSemitermVec L k n v →
      (A.sat f (subst L w (qqRel k r v)) ↔ A.sat e (qqRel k r v)))
    {n m w e f p : M} (h : R n m w e f) (he : A.ok n e) (hf : A.ok m f)
    (hw : IsSemitermVec L n m w) (hp : IsSemiformula L n p) :
    A.sat f (subst L w p) ↔ A.sat e p := by
  let P := fun q : M => ∀ n m w e f, R n m w e f → A.ok n e → A.ok m f →
    IsSemitermVec L n m w → IsSemiformula L n q → (A.sat f (subst L w q) ↔ A.sat e q)
  have dp : ℒₒᵣ-predicate P := by
    have := A.okDef
    have := A.satDef
    have := sf_def (M := M) L
    have dv : ℒₒᵣ-relation₃[M] (IsSemitermVec L) :=
      FFL.FirstOrder.Defined.to_definable ⟨(IsSemitermVec.defined (L := L) (V := M)).defined.2⟩
    have ds : ℒₒᵣ-function₂[M] (subst L) :=
      FFL.FirstOrder.Defined.to_definable ⟨(subst.defined (L := L) (V := M)).df⟩
    unfold P
    iterate 5 apply Definable.all
    apply Definable.imp
    · apply DefinableRel₅.comp (P := R) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel.comp (P := A.ok) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel.comp (P := A.ok) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel₃.comp (P := IsSemitermVec L) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel.comp (P := IsSemiformula L) <;> infer_instance
    apply Definable.biconditional
    · apply DefinableRel.comp (P := A.sat)
      · infer_instance
      · apply DefinableFunction₂.comp (F := subst L) <;> infer_instance
    · apply DefinableRel.comp (P := A.sat) <;> infer_instance
  refine Selection.strong dp ?_ p n m w e f h he hf hw hp
  intro q ih n m w e f h he hf hw hq
  rcases IsSemiformula.case_iff.mp hq with
    (⟨k,r,v,hr,hv,rfl⟩ | ⟨k,r,v,hr,hv,rfl⟩ | rfl | rfl |
     ⟨u,v,hu,hv,rfl⟩ | ⟨u,v,hu,hv,rfl⟩ | ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩)
  · exact atoms h he hf hw hr hv
  · have ha := atoms h he hf hw hr hv
    rw [substs_rel hr hv.isUTerm] at ha
    rw [substs_nrel hr hv.isUTerm, A.atom hf hr (hw.termSubstVec hv), A.atom he hr hv, ha]
  · rw [substs_verum]
    exact iff_of_true (A.verum hf) (A.verum he)
  · rw [substs_falsum]
    exact iff_of_false (A.falsum hf) (A.falsum he)
  · rw [substs_and hu.isUFormula hv.isUFormula, A.conj hf (hu.subst hw) (hv.subst hw),
      A.conj he hu hv, ih u (by simp) _ _ _ _ _ h he hf hw hu,
      ih v (by simp) _ _ _ _ _ h he hf hw hv]
  · rw [substs_or hu.isUFormula hv.isUFormula, A.disj hf (hu.subst hw) (hv.subst hw),
      A.disj he hu hv, ih u (by simp) _ _ _ _ _ h he hf hw hu,
      ih v (by simp) _ _ _ _ _ h he hf hw hv]
  · rw [substs_all hu.isUFormula, A.univ hf (hu.subst hw.qVec), A.univ he hu]
    exact forall_congr' fun _ => forall_congr' fun hx =>
      ih u (by simp) _ _ _ _ _ (lift h he hf hw hx) (A.extend he hx) (A.extend hf hx) hw.qVec hu
  · rw [substs_ex hu.isUFormula, A.ex hf (hu.subst hw.qVec), A.ex he hu]
    exact exists_congr fun _ => and_congr_right fun hx =>
      ih u (by simp) _ _ _ _ _ (lift h he hf hw hx) (A.extend he hx) (A.extend hf hx) hw.qVec hu

end Cardinals.Triples.Selection.Logic
end
