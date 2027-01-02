module

public import Cardinals.Triples.UniformWidthInduction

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

def pairExit : SetTheorySentence :=
  ∀¹ ∀¹ ∀¹ ∀¹ ∀¹ ((((((dom0 ⇜ ![#0]) ⋏ (dom0 ⇜ ![#1])) ⋏ (dom0 ⇜ ![#2])) ⋏
    (consGraph ⇜ ![#0,#1,#2])) ⋏ ((isEmpty ⇜ ![#2]) ⋏
      (((dom0 ⇜ ![#3]) ⋏ (dom0 ⇜ ![#4])) ⋏ (afterCons ⇜ ![#3,#0,#4])))) 🡒
      (sat2 ⇜ ![#3,#1,#4]))

theorem exit_pair (base : 𝗭 ⊆ T) (d i z k a : V) :
    U ⊢ (cell d i z ⋏ (numAt 0 z ⋏
      ((atOne dom0 k ⋏ atOne dom0 a) ⋏ atThree afterCons k d a))) 🡒 atThree sat2 k i a := by
  have th : 𝗭 ⊢ pairExit := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    let W : World := ⟨M,inferInstance,inferInstance,inferInstance⟩
    simp [pairExit, dom0, show translation.domain = Omega.domain from rfl, Omega.domain,
      Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq]
    intro p x u v hv hu hc hx hp hs
    let X : W.N := ⟨x,(dom_iff _).mpr hx⟩
    let D : W.N := ⟨v,(dom_iff _).mpr hv⟩
    let I : W.N := ⟨u,(dom_iff _).mpr hu⟩
    let A : W.N := ⟨p,(dom_iff _).mpr hp⟩
    rw [show (∅ : M) = (0 : W.N).val from Omega.Internal.val_zero.symm] at hc
    have h := (afterCons_iff W X D A).mp hs
    rw [(cons_iff W D I 0).mp hc] at h
    exact (sat2_iff W X I A).mpr h
  have g := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base th)
  simp only [pairExit, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply,
    LCWQIsoGödelQuote.and, typed_sub] at g
  simpa [cell, numAt_zero, atOne, atThree, Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead, Matrix.vecTail] using specFive g d i z k a

theorem pair_at (base : 𝗭 ⊆ T) {p : V} (g : Good T p)
    (hb : IsBounded p) (hp : (ℒₒᵣ).IsSemisentence (1+1) p)
    {C : Frm 0} {z i k a d : V} (hc : U ⊢ C 🡒 cell d i z)
    (hz : U ⊢ C 🡒 numAt 0 z) (hk : U ⊢ C 🡒 atOne dom0 k)
    (ha : U ⊢ C 🡒 numAt p a) (hd : U ⊢ C 🡒 (secondBody hp).subst ![fv' k,fv' i]) :
    U ⊢ C 🡒 atThree sat2 k i a := by
  have f₀ := Frame.empty (C_trans hz (numAt_mem base _ _))
  have f : Frame T C 1 ?[^&i] d := by simpa using Frame.cons base f₀ hc
  refine C_trans (CK_of_C_of_C hc (CK_of_C_of_C hz (CK_of_C_of_C
    (CK_of_C_of_C hk (C_trans ha (numAt_mem base _ _)))
    (under_cons base g hp hb f ha hk ?_)))) (exit_pair base _ _ _ _ _)
  rw [child_at]
  exact hd

theorem two_slots (base : 𝗭 ⊆ T) {p : V} (g : Good T p)
    (hb : IsBounded p) (hp : (ℒₒᵣ).IsSemisentence (1+1) p) : TwoSlots T hp := by
  intro k i a
  apply withNumber base 0
  simp only [Bootstrapping.Semiformula.shift_and, Bootstrapping.Semiformula.shift_substs,
    second_shift,shift_one,shift_numAt,shift_three]
  apply withCons base (x := i+1) (e := 0)
    (C_trans and₁ (C_trans and₁ and₂)) (C_trans and₂ (numAt_mem base 0 0))
  simp [Bootstrapping.Semiformula.shift_substs,second_shift]
  exact pair_at base g hb hp (d := 0) (z := 1) and₂ (C_trans and₁ and₂)
    (C_trans and₁ (C_trans and₁ (C_trans and₁ and₁)))
    (C_trans and₁ (C_trans and₁ (C_trans and₂ and₂)))
    (C_trans and₁ (C_trans and₁ (C_trans and₂ and₁)))

theorem width_two (base : 𝗭 ⊆ T) (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    widthTwo T M :=
  fun p => two_slots base (all_formulas base p)

theorem forward (base : 𝗭 ⊆ T) : 𝗣𝗔 ⊢ forwardComparison T :=
  forward_of_two base fun M _ _ => width_two base M

end Cardinals.Triples.UniformWidth
end
