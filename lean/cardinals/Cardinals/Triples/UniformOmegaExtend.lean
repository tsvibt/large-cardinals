module

public import Cardinals.Triples.UniformOmegaBinders

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Cardinals.Triples.Reflection Cardinals.Omega
namespace Cardinals.Triples.UniformOmega
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {T : SetTheory} [T.Presentation 𝚺 1]

open Entailment
local notation "U" => Theory.internalize V T
local notation "Frm" => Bootstrapping.Semiformula V ℒₛₑₜ
local notation "bv'" => Bootstrapping.Semiterm.bvar
local notation "fv'" => Bootstrapping.Semiterm.fvar

open scoped Cardinals.Triples.Internal
open Bootstrapping.Arithmetic

/-- The *whole* guarded body can be evaluated at every new argument.
No extraction of an unshifted numeral in T is necessary. -/
theorem bounded_all {p : V} (h : IsBounded (^∀ p)) (hp : IsUFormula ℒₒᵣ (^∀ p)) (e : V) :
    BoundedSatisfied e (^∀ p) ↔ ∀ x, BoundedSatisfied (x ∷ e) p := by
  obtain ⟨_,q,⟨t,ht,rfl⟩,hq,rfl⟩ := h.of_all
  have hq' : IsUFormula ℒₒᵣ q := by simpa [qqNLT, ht.termBShift] using hp
  rw [show (^∀ ((^#0 ^≮ termBShift ℒₒᵣ t) ^⋎ q)) = qqBall (termBShift ℒₒᵣ t) q from rfl,
    BoundedSatisfied.ball_iff ht hq hq']
  apply forall_congr'
  intro x
  rw [BoundedSatisfied.or_iff (by simp [qqNLT]) (by simp [qqNLT,ht.termBShift]) hq hq',
    BoundedSatisfied.nlt_iff (by simp) ht.termBShift, termVal_termBShift ht]
  simp [imp_iff_not_or]

theorem bounded_ex {p : V} (h : IsBounded (^∃ p)) (e : V) :
    BoundedSatisfied e (^∃ p) ↔ ∃ x, BoundedSatisfied (x ∷ e) p := by
  obtain ⟨_,q,⟨t,ht,rfl⟩,_,rfl⟩ := h.of_ex
  rw [show (^∃ ((^#0 ^< termBShift ℒₒᵣ t) ^⋏ q)) = qqBex (termBShift ℒₒᵣ t) q from rfl,
    BoundedSatisfied.bex_iff ht]
  apply exists_congr
  intro x
  rw [BoundedSatisfied.and_iff, BoundedSatisfied.lt_iff (by simp) ht.termBShift,
    termVal_termBShift ht]
  simp

def sat2 : SetTheorySemisentence 3 :=
  translation.translate “x y p. ∃ v e, !adjoinDef v y 0 ∧ !adjoinDef e x v ∧
    !boundedSatisfied.sigma e p”

theorem sat2_iff (W : World) (x y p : W.N) :
    (W.carrier ⊧/![x.val,y.val,p.val] sat2) ↔ BoundedSatisfied ?[x,y] p := by
  have h := DirectTranslation.Model.evalb_translate_iff (π := translation)
    (φ := (“x y p. ∃ v e, !adjoinDef v y 0 ∧ !adjoinDef e x v ∧ !boundedSatisfied.sigma e p” :
      ArithmeticSemisentence 3)) (e := ![x,y,p])
  rw [Triples.Internal.same] at h
  simpa [sat2, Matrix.comp_vecCons', Matrix.constant_eq_singleton] using h

def extendRule (P Q : SetTheorySemisentence 3) : SetTheorySentence :=
  ∀¹ ∀¹ ∀¹ ((((dom0 ⇜ ![#0]) ⋏ ((dom0 ⇜ ![#1]) ⋏ (dom0 ⇜ ![#2]))) ⋏
    (((P ⇜ ![#0,#0,#1]) ⋏ (boundedCode ⇜ ![#1])) ⋏ Q)) 🡒 (sat ⇜ ![#2,#1]))

def extendHyp (P : SetTheorySemisentence 3) (Q : Frm 0) (a c i : V) :=
  ((atOne dom0 a ⋏ (atOne dom0 c ⋏ atOne dom0 i)) ⋏
    ((atThree P a a c ⋏ atOne boundedCode c) ⋏ Q))

def nextSat (i a : V) : Frm 1 :=
  (⌜sat2⌝ : Frm 3).subst ![bv' 0, fv' i, fv' a]

variable {P : SetTheorySemisentence 3}

theorem extend_all (base : 𝗭 ⊆ T)
    (h : ∀ (W : World) (a b c : W.N), (W.carrier ⊧/![a.val,b.val,c.val] P) →
      c = qqAll a) (a c i : V) :
    U ⊢ extendHyp P (∀¹ ((⌜dom0⌝ : Frm 1) 🡒 nextSat i a)) a c i 🡒 atTwo sat i c := by
  have ext : 𝗭 ⊢ extendRule P (∀¹ ((dom0 ⇜ ![#0]) 🡒 (sat2 ⇜ ![#0,#3,#1]))) := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    let W : World := ⟨M,inferInstance,inferInstance,inferInstance⟩
    simp [extendRule, dom0, show translation.domain = Omega.domain from rfl, Omega.domain,
      Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq]
    intro y z p hp hz hy e hb hs
    let A : W.N := ⟨p,(dom_iff _).mpr hp⟩
    let Y : W.N := ⟨y,(dom_iff _).mpr hy⟩
    let Z' : W.N := ⟨z,(dom_iff _).mpr hz⟩
    have hz' := (boundedCode_iff W Z').mp hb
    apply (sat_iff W Y Z').mpr
    rw [h W A A Z' e] at hz' ⊢
    apply (bounded_all hz'.1 hz'.2 _).mpr
    intro x
    exact (sat2_iff W x Y A).mp (hs x.val ((dom_iff _).mp x.dom))
  have d := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base ext)
  simp only [extendRule, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply,
    LCWQIsoGödelQuote.and, typed_sub] at d
  simpa [extendHyp, atOne, atTwo, atThree, nextSat, SemitermVec.q,
    Bootstrapping.Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail] using
    TProof.specialize₃! d (fv' a) (fv' c) (fv' i)

theorem extend_ex (base : 𝗭 ⊆ T)
    (h : ∀ (W : World) (a b c : W.N), (W.carrier ⊧/![a.val,b.val,c.val] P) →
      c = qqExs a) (a c i : V) :
    U ⊢ extendHyp P (∃¹ ((⌜dom0⌝ : Frm 1) ⋏ nextSat i a)) a c i 🡒 atTwo sat i c := by
  have ext : 𝗭 ⊢ extendRule P (∃¹ ((dom0 ⇜ ![#0]) ⋏ (sat2 ⇜ ![#0,#3,#1]))) := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    let W : World := ⟨M,inferInstance,inferInstance,inferInstance⟩
    simp [extendRule, dom0, show translation.domain = Omega.domain from rfl, Omega.domain,
      Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq]
    intro y z p hp hz hy e hb x hx d
    let A : W.N := ⟨p,(dom_iff _).mpr hp⟩
    let Y : W.N := ⟨y,(dom_iff _).mpr hy⟩
    let Z' : W.N := ⟨z,(dom_iff _).mpr hz⟩
    have hz' := (boundedCode_iff W Z').mp hb
    apply (sat_iff W Y Z').mpr
    rw [h W A A Z' e] at hz' ⊢
    apply (bounded_ex hz'.1 _).mpr
    exact ⟨⟨x,(dom_iff _).mpr hx⟩,(sat2_iff W _ Y A).mp d⟩
  have d := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base ext)
  simp only [extendRule, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply,
    LCWQIsoGödelQuote.and, LCWQIsoGödelQuote.exs, typed_sub] at d
  simpa [extendHyp, atOne, atTwo, atThree, nextSat, SemitermVec.q,
    Bootstrapping.Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail] using
    TProof.specialize₃! d (fv' a) (fv' c) (fv' i)

end Cardinals.Triples.UniformOmega
end
