module

public import Cardinals.Triples.UniformOmegaRoots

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

def consGraph : SetTheorySemisentence 3 :=
  translation.translate “d x e. !adjoinDef d x e”

def entry : SetTheorySemisentence 3 :=
  translation.translate “y e j. !nthDef y e j”

theorem cons_iff (W : World) (d x e : W.N) :
    (W.carrier ⊧/![d.val,x.val,e.val] consGraph) ↔ d = x ∷ e := by
  have h := DirectTranslation.Model.evalb_translate_iff (π := translation)
    (φ := (“d x e. !adjoinDef d x e” : ArithmeticSemisentence 3)) (e := ![d,x,e])
  rw [Triples.Internal.same] at h
  simpa [consGraph, Matrix.comp_vecCons', Matrix.constant_eq_singleton] using h

theorem entry_iff (W : World) (y e j : W.N) :
    (W.carrier ⊧/![y.val,e.val,j.val] entry) ↔ y = e.[j] := by
  have h := DirectTranslation.Model.evalb_translate_iff (π := translation)
    (φ := (“y e j. !nthDef y e j” : ArithmeticSemisentence 3)) (e := ![y,e,j])
  rw [Triples.Internal.same] at h
  simpa [entry, Matrix.comp_vecCons', Matrix.constant_eq_singleton] using h

def cell (d x e : V) : Frm 0 :=
  ((atOne dom0 d ⋏ atOne dom0 x) ⋏ atOne dom0 e) ⋏ atThree consGraph d x e

@[simp] theorem shift_cell (d x e : V) :
    (cell d x e).shift = cell (d+1) (x+1) (e+1) := by simp [cell]

def consRule : SetTheorySentence :=
  ∀¹ ∀¹ (((dom0 ⇜ ![#0]) ⋏ (dom0 ⇜ ![#1])) 🡒
    ∃¹ ((((dom0 ⇜ ![#0]) ⋏ (dom0 ⇜ ![#1])) ⋏ (dom0 ⇜ ![#2])) ⋏ consGraph))

theorem withCons (base : 𝗭 ⊆ T) {C R : Frm 0} {x e : V}
    (hx : U ⊢ C 🡒 atOne dom0 x) (he : U ⊢ C 🡒 atOne dom0 e)
    (h : U ⊢ C.shift ⋏ cell 0 (x+1) (e+1) 🡒 R.shift) : U ⊢ C 🡒 R := by
  have th : 𝗭 ⊢ consRule := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    let W : World := ⟨M,inferInstance,inferInstance,inferInstance⟩
    simp [consRule, dom0, show translation.domain = Omega.domain from rfl, Omega.domain,
      Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq]
    intro v u hu hv
    let X : W.N := ⟨u,(dom_iff _).mpr hu⟩
    let E : W.N := ⟨v,(dom_iff _).mpr hv⟩
    exact ⟨(X ∷ E).val, ⟨⟨(dom_iff _).mp (X ∷ E).dom,hu⟩,hv⟩,
      (cons_iff W _ X E).mpr rfl⟩
  have d := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base th)
  simp only [consRule, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply,
    LCWQIsoGödelQuote.and, LCWQIsoGödelQuote.exs, typed_sub] at d
  have g := TProof.specialize₂! d (fv' x) (fv' e)
  simp [Bootstrapping.Semiformula.substs_substs, SemitermVec.q] at g
  refine C_trans (CK_of_C_of_C (C_trans (CK_of_C_of_C hx he) g) C_id) ?_
  · apply CK_of_CC
    apply eliminate
    rw [Bootstrapping.Semiformula.shift_imp]
    apply C_swap
    apply CC_of_CK
    simpa [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs,
      Bootstrapping.Semiformula.substs_substs, SemitermVec.q, cell, atThree, atOne,
      closed_shift, Matrix.vecHead, Matrix.vecTail] using h

theorem specSix {P : Frm 6} (d : U ⊢ ∀¹ ∀¹ ∀¹ ∀¹ ∀¹ ∀¹ P) (i j k a b c : V) :
    U ⊢ P.subst ![fv' i, fv' j, fv' k, fv' a, fv' b, fv' c] := by
  have h : U ⊢ ∀¹ P.subst (SemitermVec.q ![fv' j, fv' k, fv' a, fv' b, fv' c]) := by
    simpa using specFive d j k a b c
  simpa [Bootstrapping.Semiformula.substs_substs] using TProof.specialize! h (fv' i)

def headRule : SetTheorySentence :=
  ∀¹ ∀¹ ∀¹ ∀¹ ((((((dom0 ⇜ ![#0]) ⋏ (dom0 ⇜ ![#1])) ⋏ (dom0 ⇜ ![#2])) ⋏
    (consGraph ⇜ ![#0,#1,#2])) ⋏ (isEmpty ⇜ ![#3])) 🡒 (entry ⇜ ![#1,#0,#3]))

theorem head_read (base : 𝗭 ⊆ T) (d x e j : V) :
    U ⊢ (cell d x e ⋏ numAt 0 j) 🡒 atThree entry x d j := by
  have th : 𝗭 ⊢ headRule := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    let W : World := ⟨M,inferInstance,inferInstance,inferInstance⟩
    simp [headRule, dom0, show translation.domain = Omega.domain from rfl, Omega.domain,
      Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq]
    intro e' x' d' hd hx he hc
    let X : W.N := ⟨x',(dom_iff _).mpr hx⟩
    let D : W.N := ⟨d',(dom_iff _).mpr hd⟩
    let E : W.N := ⟨e',(dom_iff _).mpr he⟩
    rw [show (∅ : M) = (0 : W.N).val from Omega.Internal.val_zero.symm]
    exact (entry_iff W X D 0).mpr (by rw [(cons_iff W D X E).mp hc, nth_adjoin_zero])
  have g := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base th)
  simp only [headRule, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply,
    LCWQIsoGödelQuote.and, typed_sub] at g
  simpa [cell, numAt_zero, atOne, atThree, Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead, Matrix.vecTail] using TProof.specialize₄! g (fv' d) (fv' x) (fv' e) (fv' j)

def tailRule : SetTheorySentence :=
  ∀¹ ∀¹ ∀¹ ∀¹ ∀¹ ∀¹ ((((((dom0 ⇜ ![#0]) ⋏ (dom0 ⇜ ![#1])) ⋏ (dom0 ⇜ ![#2])) ⋏
    (consGraph ⇜ ![#0,#1,#2])) ⋏ (((dom0 ⇜ ![#3]) ⋏ (dom0 ⇜ ![#4])) ⋏
    ((entry ⇜ ![#3,#2,#4]) ⋏ (increment ⇜ ![#4,#5])))) 🡒 (entry ⇜ ![#3,#0,#5]))

theorem tail_read (base : 𝗭 ⊆ T) (d x e y j k : V) :
    U ⊢ (cell d x e ⋏ ((atOne dom0 y ⋏ atOne dom0 j) ⋏
      (atThree entry y e j ⋏ atTwo increment j k))) 🡒 atThree entry y d k := by
  have th : 𝗭 ⊢ tailRule := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    let W : World := ⟨M,inferInstance,inferInstance,inferInstance⟩
    simp [tailRule, dom0, show translation.domain = Omega.domain from rfl, Omega.domain,
      Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq, increment]
    intro j' y' e' x' d' hd hx he hc hy hj hr
    let X : W.N := ⟨x',(dom_iff _).mpr hx⟩
    let D : W.N := ⟨d',(dom_iff _).mpr hd⟩
    let E : W.N := ⟨e',(dom_iff _).mpr he⟩
    let Y : W.N := ⟨y',(dom_iff _).mpr hy⟩
    let J : W.N := ⟨j',(dom_iff _).mpr hj⟩
    rw [show succ j' = (J+1).val by rw [Omega.Internal.val_add, Omega.Internal.val_one,
      plus_one hj]]
    apply (entry_iff W Y D (J+1)).mpr
    rw [(cons_iff W D X E).mp hc, nth_adjoin_succ]
    exact (entry_iff W Y E J).mp hr
  have g := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base th)
  simp only [tailRule, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply,
    LCWQIsoGödelQuote.and, typed_sub] at g
  simpa [cell, atOne, atTwo, atThree, Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead, Matrix.vecTail] using specSix g d x e y j k

end Cardinals.Triples.UniformWidth
end
