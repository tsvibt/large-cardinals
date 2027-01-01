module

public import Cardinals.Triples.SelectionLogic

/-!
# Comparing readings of internal formulas

Atomic agreement extends to every code in a PA model as soon as the
environment relation is arithmetic and is preserved by pushing a name.
Reading the free-variable shift gives another compositional reading, so the
same induction handles both change of representatives and shift.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection.Logic
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {L : Language} [L.Encodable] [L.LORDefinable]
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The two interpretations can even have different environment encodings.
Only the relation between their valid assignments needs to be definable in
addition to the definability already required of each reading. -/
theorem compare_iff (A B : Logic L M) {R : M → M → M → Prop}
    (d : ℒₒᵣ-relation₃ R) (domain : ∀ x, A.name x ↔ B.name x)
    (lift : ∀ {n e f x}, R n e f → A.ok n e → B.ok n f → A.name x →
      R (n+1) (A.push x e) (B.push x f))
    (atoms : ∀ {n e f k r v}, R n e f → A.ok n e → B.ok n f →
      L.IsRel k r → IsSemitermVec L k n v → (B.sat f (qqRel k r v) ↔ A.sat e (qqRel k r v)))
    {n e f p : M} (h : R n e f) (he : A.ok n e) (hf : B.ok n f) (hp : IsSemiformula L n p) :
    B.sat f p ↔ A.sat e p := by
  let P : M → Prop := fun i => ∀ j a b, R j a b → A.ok j a → B.ok j b →
    IsSemiformula L j i → (B.sat b i ↔ A.sat a i)
  have dp : ℒₒᵣ-predicate P := by
    have := A.okDef
    have := B.okDef
    have := A.satDef
    have := B.satDef
    have := sf_def (M := M) L
    unfold P
    definability
  refine strong dp ?_ p n e f h he hf hp
  intro i ih j a b rel ha hb hi
  rcases IsSemiformula.case_iff.mp hi with
    (⟨k,r,v,hr,hv,rfl⟩ | ⟨k,r,v,hr,hv,rfl⟩ | rfl | rfl |
      ⟨u,v,hu,hv,rfl⟩ | ⟨u,v,hu,hv,rfl⟩ | ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩)
  · exact atoms rel ha hb hr hv
  · rw [B.atom hb hr hv, A.atom ha hr hv]
    exact not_congr (atoms rel ha hb hr hv)
  · exact iff_of_true (B.verum hb) (A.verum ha)
  · exact iff_of_false (B.falsum hb) (A.falsum ha)
  · rw [B.conj hb hu hv, A.conj ha hu hv]
    exact and_congr (ih u (by simp) j a b rel ha hb hu) (ih v (by simp) j a b rel ha hb hv)
  · rw [B.disj hb hu hv, A.disj ha hu hv]
    exact or_congr (ih u (by simp) j a b rel ha hb hu) (ih v (by simp) j a b rel ha hb hv)
  · rw [B.univ hb hu, A.univ ha hu]
    apply forall_congr'
    intro x
    rw [← domain x]
    apply imp_congr_right
    intro hx
    exact ih u (by simp) _ _ _ (lift rel ha hb hx)
      (A.extend ha hx) (B.extend hb ((domain x).mp hx)) hu
  · rw [B.ex hb hu, A.ex ha hu]
    apply exists_congr
    intro x
    rw [← domain x]
    apply and_congr_right
    intro hx
    exact ih u (by simp) _ _ _ (lift rel ha hb hx)
      (A.extend ha hx) (B.extend hb ((domain x).mp hx)) hu

theorem congr_iff (A : Logic L M) {R : M → M → M → Prop} (d : ℒₒᵣ-relation₃ R)
    (lift : ∀ {n e f x}, R n e f → A.ok n e → A.ok n f → A.name x →
      R (n+1) (A.push x e) (A.push x f))
    (atoms : ∀ {n e f k r v}, R n e f → A.ok n e → A.ok n f →
      L.IsRel k r → IsSemitermVec L k n v → (A.sat f (qqRel k r v) ↔ A.sat e (qqRel k r v)))
    {n e f p : M} (h : R n e f) (he : A.ok n e) (hf : A.ok n f) (hp : IsSemiformula L n p) :
    A.sat f p ↔ A.sat e p :=
  A.compare_iff A d (fun _ => Iff.rfl) lift atoms h he hf hp

def shifted (A : Logic L M) : Logic L M where
  ok := A.ok
  sat e p := A.sat e (shift L p)
  name := A.name
  push := A.push
  okDef := A.okDef
  satDef := by
    have := A.satDef
    have ds : ℒₒᵣ-function₁[M] (shift L) :=
      FFL.FirstOrder.Defined.to_definable ⟨(shift.defined (L := L) (V := M)).df⟩
    apply DefinableRel.comp (P := A.sat)
    · infer_instance
    apply DefinableFunction₁.comp (F := shift L)
    infer_instance
  extend := A.extend
  verum := by
    intro n e he
    rw [shift_verum]
    exact A.verum he
  falsum := by
    intro n e he
    rw [shift_falsum]
    exact A.falsum he
  atom := by
    intro n e k r v he hr hv
    rw [shift_nrel hr hv.isUTerm, shift_rel hr hv.isUTerm]
    exact A.atom he hr hv.termShiftVec
  conj := by
    intro n e p q he hp hq
    rw [shift_and hp.isUFormula hq.isUFormula]
    exact A.conj he hp.shift hq.shift
  disj := by
    intro n e p q he hp hq
    rw [shift_or hp.isUFormula hq.isUFormula]
    exact A.disj he hp.shift hq.shift
  univ := by
    intro n e p he hp
    rw [shift_all hp.isUFormula]
    exact A.univ he hp.shift
  ex := by
    intro n e p he hp
    rw [shift_exs hp.isUFormula]
    exact A.ex he hp.shift

theorem shift_iff (A : Logic L M) {R : M → M → M → Prop} (d : ℒₒᵣ-relation₃ R)
    (lift : ∀ {n e f x}, R n e f → A.ok n e → A.ok n f → A.name x →
      R (n+1) (A.push x e) (A.push x f))
    (atoms : ∀ {n e f k r v}, R n e f → A.ok n e → A.ok n f →
      L.IsRel k r → IsSemitermVec L k n v →
      (A.sat f (shift L (qqRel k r v)) ↔ A.sat e (qqRel k r v)))
    {n e f p : M} (h : R n e f) (he : A.ok n e) (hf : A.ok n f) (hp : IsSemiformula L n p) :
    A.sat f (shift L p) ↔ A.sat e p :=
  A.compare_iff A.shifted d (fun _ => Iff.rfl) lift atoms h he hf hp

end Cardinals.Triples.Selection.Logic
end
