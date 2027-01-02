module

public import Cardinals.Triples.UniformWidthLaw

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Cardinals.Triples.Reflection Cardinals.Omega
open Cardinals.Triples.UniformOmega
namespace Cardinals.Triples.UniformWidth
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {T : SetTheory} [T.Presentation 𝚺 1]

open Entailment
local notation "U" => Theory.internalize V T
local notation "Frm" => Bootstrapping.Semiformula V ℒₛₑₜ
local notation "bv'" => Bootstrapping.Semiterm.bvar
local notation "fv'" => Bootstrapping.Semiterm.fvar

open scoped Cardinals.Triples.Internal
open Bootstrapping.Arithmetic

variable {x y z : V} {P : SetTheorySemisentence 3}
def vec_booleanRule (P : SetTheorySemisentence 3) (X : SetTheorySemisentence 4) :=
  ∀¹ ∀¹ ∀¹ ∀¹ (((((dom0 ⇜ ![#0]) ⋏ (dom0 ⇜ ![#1])) ⋏
    ((dom0 ⇜ ![#2]) ⋏ (dom0 ⇜ ![#3]))) ⋏
    (((P ⇜ ![#0,#1,#2]) ⋏ ((boundedCode ⇜ ![#0]) ⋏ (boundedCode ⇜ ![#1]))) ⋏ X)) 🡒
      (truthAt ⇜ ![#3,#2]))

theorem vec_and_internal (base : 𝗭 ⊆ T)
    (h : ∀ (W : World) (a b c : W.N), (W.carrier ⊧/![a.val,b.val,c.val] P) →
      c = a ^⋏ b) (a b c i : V) :
    U ⊢ booleanHyp P (atTwo truthAt i a ⋏ atTwo truthAt i b) a b c i 🡒 atTwo truthAt i c := by
  have ext : 𝗭 ⊢ vec_booleanRule P ((truthAt ⇜ ![#3,#0]) ⋏ (truthAt ⇜ ![#3,#1])) := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    let W : World := ⟨M,inferInstance,inferInstance,inferInstance⟩
    simp [vec_booleanRule, dom0, show translation.domain = Omega.domain from rfl, Omega.domain,
      Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq]
    intro u w v t ht hv hw hu hp _ _ ha hb
    let A' : W.N := ⟨t,(dom_iff _).mpr ht⟩
    let B' : W.N := ⟨v,(dom_iff _).mpr hv⟩
    let Y : W.N := ⟨u,(dom_iff _).mpr hu⟩
    let Z' : W.N := ⟨w,(dom_iff _).mpr hw⟩
    apply (truthAt_iff W Y Z').mpr
    rw [h W A' B' Z' hp]
    exact BoundedSatisfied.and_iff.mpr ⟨(truthAt_iff W Y A').mp ha, (truthAt_iff W Y B').mp hb⟩
  have d := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base ext)
  simp only [vec_booleanRule, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply,
    LCWQIsoGödelQuote.and, typed_sub] at d
  simpa [booleanHyp, atOne, atTwo, atThree, Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead, Matrix.vecTail] using TProof.specialize₄! d (fv' a) (fv' b) (fv' c) (fv' i)

theorem vec_or_internal (base : 𝗭 ⊆ T)
    (h : ∀ (W : World) (a b c : W.N), (W.carrier ⊧/![a.val,b.val,c.val] P) →
      c = a ^⋎ b) (a b c i : V) :
    U ⊢ booleanHyp P (atTwo truthAt i a ⋎ atTwo truthAt i b) a b c i 🡒 atTwo truthAt i c := by
  have ext : 𝗭 ⊢ vec_booleanRule P ((truthAt ⇜ ![#3,#0]) ⋎ (truthAt ⇜ ![#3,#1])) := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    let W : World := ⟨M,inferInstance,inferInstance,inferInstance⟩
    simp [vec_booleanRule, dom0, show translation.domain = Omega.domain from rfl, Omega.domain,
      Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq]
    intro u w v t ht hv hw hu hp ta tb hs
    let A' : W.N := ⟨t,(dom_iff _).mpr ht⟩
    let B' : W.N := ⟨v,(dom_iff _).mpr hv⟩
    let Y : W.N := ⟨u,(dom_iff _).mpr hu⟩
    let Z' : W.N := ⟨w,(dom_iff _).mpr hw⟩
    apply (truthAt_iff W Y Z').mpr
    rw [h W A' B' Z' hp]
    obtain ⟨pa,qa⟩ := (boundedCode_iff W A').mp ta
    obtain ⟨pb,qb⟩ := (boundedCode_iff W B').mp tb
    exact (BoundedSatisfied.or_iff pa qa pb qb).mpr
      (hs.imp (truthAt_iff W Y A').mp (truthAt_iff W Y B').mp)
  have d := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base ext)
  simp only [vec_booleanRule, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply,
    LCWQIsoGödelQuote.and, LCWQIsoGödelQuote.or, typed_sub] at d
  simpa [booleanHyp, atOne, atTwo, atThree, Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead, Matrix.vecTail] using TProof.specialize₄! d (fv' a) (fv' b) (fv' c) (fv' i)


def afterCons : SetTheorySemisentence 3 :=
  translation.translate “x y p. ∃ e, !adjoinDef e x y ∧ !boundedSatisfied.sigma e p”

theorem afterCons_iff (W : World) (x y p : W.N) :
    (W.carrier ⊧/![x.val,y.val,p.val] afterCons) ↔ BoundedSatisfied (x ∷ y) p := by
  have h := DirectTranslation.Model.evalb_translate_iff (π := translation)
    (φ := (“x y p. ∃ e, !adjoinDef e x y ∧ !boundedSatisfied.sigma e p” :
      ArithmeticSemisentence 3)) (e := ![x,y,p])
  rw [Triples.Internal.same] at h
  simpa [afterCons, Matrix.comp_vecCons', Matrix.constant_eq_singleton] using h

def vec_extendRule (P Q : SetTheorySemisentence 3) : SetTheorySentence :=
  ∀¹ ∀¹ ∀¹ ((((dom0 ⇜ ![#0]) ⋏ ((dom0 ⇜ ![#1]) ⋏ (dom0 ⇜ ![#2]))) ⋏
    (((P ⇜ ![#0,#0,#1]) ⋏ (boundedCode ⇜ ![#1])) ⋏ Q)) 🡒 (truthAt ⇜ ![#2,#1]))

def vec_nextSat (i a : V) : Frm 1 :=
  (⌜afterCons⌝ : Frm 3).subst ![bv' 0, fv' i, fv' a]


theorem vec_extend_all (base : 𝗭 ⊆ T)
    (h : ∀ (W : World) (a b c : W.N), (W.carrier ⊧/![a.val,b.val,c.val] P) →
      c = qqAll a) (a c i : V) :
    U ⊢ extendHyp P (∀¹ ((⌜dom0⌝ : Frm 1) 🡒 vec_nextSat i a)) a c i 🡒 atTwo truthAt i c := by
  have ext : 𝗭 ⊢ vec_extendRule P (∀¹ ((dom0 ⇜ ![#0]) 🡒 (afterCons ⇜ ![#0,#3,#1]))) := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    let W : World := ⟨M,inferInstance,inferInstance,inferInstance⟩
    simp [vec_extendRule, dom0, show translation.domain = Omega.domain from rfl, Omega.domain,
      Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq]
    intro y z p hp hz hy e hb hs
    let A : W.N := ⟨p,(dom_iff _).mpr hp⟩
    let Y : W.N := ⟨y,(dom_iff _).mpr hy⟩
    let Z' : W.N := ⟨z,(dom_iff _).mpr hz⟩
    have hz' := (boundedCode_iff W Z').mp hb
    apply (truthAt_iff W Y Z').mpr
    rw [h W A A Z' e] at hz' ⊢
    apply (bounded_all hz'.1 hz'.2 _).mpr
    intro x
    exact (afterCons_iff W x Y A).mp (hs x.val ((dom_iff _).mp x.dom))
  have d := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base ext)
  simp only [vec_extendRule, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply,
    LCWQIsoGödelQuote.and, typed_sub] at d
  simpa [extendHyp, atOne, atTwo, atThree, vec_nextSat, SemitermVec.q,
    Bootstrapping.Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail] using
    TProof.specialize₃! d (fv' a) (fv' c) (fv' i)

theorem vec_extend_ex (base : 𝗭 ⊆ T)
    (h : ∀ (W : World) (a b c : W.N), (W.carrier ⊧/![a.val,b.val,c.val] P) →
      c = qqExs a) (a c i : V) :
    U ⊢ extendHyp P (∃¹ ((⌜dom0⌝ : Frm 1) ⋏ vec_nextSat i a)) a c i 🡒 atTwo truthAt i c := by
  have ext : 𝗭 ⊢ vec_extendRule P (∃¹ ((dom0 ⇜ ![#0]) ⋏ (afterCons ⇜ ![#0,#3,#1]))) := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    let W : World := ⟨M,inferInstance,inferInstance,inferInstance⟩
    simp [vec_extendRule, dom0, show translation.domain = Omega.domain from rfl, Omega.domain,
      Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq]
    intro y z p hp hz hy e hb x hx d
    let A : W.N := ⟨p,(dom_iff _).mpr hp⟩
    let Y : W.N := ⟨y,(dom_iff _).mpr hy⟩
    let Z' : W.N := ⟨z,(dom_iff _).mpr hz⟩
    have hz' := (boundedCode_iff W Z').mp hb
    apply (truthAt_iff W Y Z').mpr
    rw [h W A A Z' e] at hz' ⊢
    apply (bounded_ex hz'.1 _).mpr
    exact ⟨⟨x,(dom_iff _).mpr hx⟩,(afterCons_iff W _ Y A).mp d⟩
  have d := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base ext)
  simp only [vec_extendRule, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply,
    LCWQIsoGödelQuote.and, LCWQIsoGödelQuote.exs, typed_sub] at d
  simpa [extendHyp, atOne, atTwo, atThree, vec_nextSat, SemitermVec.q,
    Bootstrapping.Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail] using
    TProof.specialize₃! d (fv' a) (fv' c) (fv' i)

end Cardinals.Triples.UniformWidth
end
