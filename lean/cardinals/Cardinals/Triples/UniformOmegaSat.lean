module

public import Cardinals.Triples.UniformOmegaInduction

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

def sat : SetTheorySemisentence 2 :=
  translation.translate “y b. ∃ e, !adjoinDef e y 0 ∧ !boundedSatisfied.sigma e b”

theorem sat_iff (W : World) (y b : W.N) :
    (W.carrier ⊧/![y.val,b.val] sat) ↔ BoundedSatisfied ?[y] b := by
  have h := DirectTranslation.Model.evalb_doubleton_translate_iff (π := translation)
    (φ := (“y b. ∃ e, !adjoinDef e y 0 ∧ !boundedSatisfied.sigma e b” :
      ArithmeticSemisentence 2)) (x := y) (y := b)
  rw [Triples.Internal.same] at h
  simpa [sat] using h

def exitRule (P : SetTheorySemisentence 3) : SetTheorySentence :=
  ∀¹ ∀¹ ∀¹ ((((dom0 ⇜ ![#0]) ⋏ ((dom0 ⇜ ![#1]) ⋏ (dom0 ⇜ ![#2]))) ⋏
    ((P ⇜ ![#0,#0,#1]) ⋏ (sat ⇜ ![#2,#0]))) 🡒 (assertion ⇜ ![#1]))

theorem witness_at (W : World) (x : W.N) (Q : Reflection.Predicate) :
    (W.carrier ⊧/![x.val] (translation.translate Q.val)) ↔ Holds Q x := by
  have ht := DirectTranslation.Model.evalb_singleton_translate_iff (π := translation)
    (φ := Q.val) (x := x)
  rw [Triples.Internal.same] at ht
  exact ht

theorem exit_proof {P : SetTheorySemisentence 3}
    (h : ∀ (W : World) (a b c : W.N), (W.carrier ⊧/![a.val,b.val,c.val] P) → c = qqExs a) :
    𝗭 ⊢ exitRule P := by
  apply SetTheory.complete.{0}
  intro M _ _ _
  let W : World := ⟨M, inferInstance, inferInstance, inferInstance⟩
  simp [exitRule, dom0, show translation.domain = Omega.domain from rfl, Omega.domain,
    Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq, -and_imp]
  intro y c a ha hc hy hp hs
  let A : W.N := ⟨a,(dom_iff _).mpr ha⟩
  let Y : W.N := ⟨y,(dom_iff _).mpr hy⟩
  let X : W.N := ⟨c,(dom_iff _).mpr hc⟩
  unfold assertion
  refine (witness_at W X syntaxTests.partialTrue).mpr ((truth_witness X).mpr ?_)
  rw [h W A A X hp]
  exact ⟨A, (lt_adjoin' 7 A).le, rfl, Y, (sat_iff W Y A).mp hs⟩

theorem exit_internal (base : 𝗭 ⊆ T) (b : V) {C : Frm 0} {a c i : V}
    (ha : U ⊢ C 🡒 numAt b a) (hc : U ⊢ C 🡒 numAt (qqExs b) c)
    (hi : U ⊢ C 🡒 atOne dom0 i) (hs : U ⊢ C 🡒 atTwo sat i a) :
    U ⊢ C 🡒 atOne assertion c := by
  obtain ⟨P,p,h⟩ := produces_ex base b b
  have d := internal_provable_of_outer_provable (V := V)
    (Axiomatized.weakening base (exit_proof h))
  simp only [exitRule, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply,
    LCWQIsoGödelQuote.and, typed_sub] at d
  refine C_trans (CK_of_C_of_C
    (CK_of_C_of_C (C_trans ha (numAt_mem base _ _))
      (CK_of_C_of_C (C_trans hc (numAt_mem base _ _)) hi))
    (CK_of_C_of_C (p.use ha ha hc) hs)) ?_
  simpa [atOne, atTwo, atThree, Bootstrapping.Semiformula.substs_substs, Matrix.vecHead,
    Matrix.vecTail] using TProof.specialize₃! d (fv' a) (fv' c) (fv' i)

def Tracks (T : SetTheory) [T.Presentation 𝚺 1] (b : V) (B : Frm 1) :=
  ∀ i j : V, Theory.internalize V T ⊢ ((atOne dom0 i ⋏ atVar B i) ⋏ numAt b j) 🡒 atTwo sat i j

theorem matrix_of_tracks (base : 𝗭 ⊆ T) {b : V} {B : Frm 1} (hb : B.shift = B)
    (e : direct 1 b = B.val) (d : Tracks T b B) :
    Provable T (matrixImp ⌜assertion⌝ b) := by
  have t : U ⊢ (atOne dom0 0 ⋏ atVar B 0) 🡒 numAt (qqExs b) 1 🡒 atOne assertion 1 := by
    apply CC_of_CK
    apply withNumber base b
    simp [atVar, Bootstrapping.Semiformula.shift_substs, hb]
    exact exit_internal base b and₂ (C_trans and₁ and₂)
      (C_trans and₁ (C_trans and₁ and₁)) (C_trans (CK_of_C_of_C (C_trans and₁ and₁) and₂)
        (d 1 0))
  have a : U ⊢ ((⌜dom0⌝ : Frm 1) ⋏ B).free 🡒
      ((numberFormula (qqExs b)).free 🡒 (⌜assertion⌝ : Frm 1).free).shift := by
    simpa [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, hb,
      closed_shift, number_shift, atOne, atVar, numAt] using t
  rw [TProvable.iff_provable, Bootstrapping.Semiformula.val_imp,
    Bootstrapping.Semiformula.free_val, Bootstrapping.Semiformula.val_and,
    Bootstrapping.Semiformula.val_shift, Bootstrapping.Semiformula.val_imp,
    Bootstrapping.Semiformula.free_val, Bootstrapping.Semiformula.free_val] at a
  rw [matrixImp, e]
  exact a

end Cardinals.Triples.UniformOmega
end
