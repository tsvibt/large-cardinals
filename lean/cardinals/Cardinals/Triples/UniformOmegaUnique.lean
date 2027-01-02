module

public import Cardinals.Triples.UniformOmegaProof

/-! Functionality of the numeral graph in the internal proof calculus. -/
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

def same : SetTheorySemisentence 2 := “x y. x = y”

def uniqueZero : SetTheorySentence :=
  ∀¹ ∀¹ ((isEmpty ⇜ ![#0]) 🡒 (isEmpty ⇜ ![#1]) 🡒 same)

def uniqueStep : SetTheorySentence :=
  ∀¹ ∀¹ ∀¹ ∀¹ (((same ⇜ ![#0, #1]) ⋏
    ((increment ⇜ ![#0, #3]) ⋏ (increment ⇜ ![#1, #2]))) 🡒 (same ⇜ ![#2, #3]))

theorem uniqueZero_proof : 𝗭 ⊢ uniqueZero := by
  apply SetTheory.complete.{0}
  intro M _ _ _
  simp [uniqueZero, same]

theorem uniqueStep_proof : 𝗭 ⊢ uniqueStep := by
  apply SetTheory.complete.{0}
  intro M _ _ _
  simp [uniqueStep, same, increment]

theorem typed_sub {n m : ℕ} (φ : SetTheorySemisentence n)
    (w : Fin n → ClosedSemiterm ℒₛₑₜ m) :
    (⌜φ ⇜ w⌝ : Frm m) = (⌜φ⌝ : Frm n).subst (fun i => ⌜w i⌝) := by
  apply Bootstrapping.Semiformula.ext
  exact subst_quote _ _

theorem closed_shift {k : ℕ} (φ : SetTheorySemisentence k) :
    (⌜φ⌝ : Frm k).shift = ⌜φ⌝ := by
  apply Bootstrapping.Semiformula.ext
  exact Semisentence.shift_quote φ

def functional (P : Frm 1) : Frm 0 :=
  P.subst ![fv' 0] 🡒 P.subst ![fv' 1] 🡒 (⌜same⌝ : Frm 2).subst ![fv' 0, fv' 1]

theorem initial (base : 𝗭 ⊆ T) : U ⊢ functional ⌜isEmpty⌝ := by
  have h : U ⊢ ⌜uniqueZero⌝ :=
    internal_provable_of_outer_provable (Axiomatized.weakening base uniqueZero_proof)
  simp only [uniqueZero, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply, typed_sub] at h
  simpa [functional, Bootstrapping.Semiformula.substs_substs] using
    TProof.specialize₂! h (fv' 0) (fv' 1)

theorem succ_agree (base : 𝗭 ⊆ T) :
    U ⊢ (((⌜same⌝ : Frm 2).subst ![fv' 0, fv' 1]) ⋏
      ((⌜increment⌝ : Frm 2).subst ![fv' 0, fv' (1+1+1)] ⋏
       (⌜increment⌝ : Frm 2).subst ![fv' 1, fv' (1+1)])) 🡒
       (⌜same⌝ : Frm 2).subst ![fv' (1+1), fv' (1+1+1)] := by
  have h : U ⊢ ⌜uniqueStep⌝ :=
    internal_provable_of_outer_provable (Axiomatized.weakening base uniqueStep_proof)
  simp only [uniqueStep, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply,
    LCWQIsoGödelQuote.and, typed_sub] at h
  simpa [Bootstrapping.Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail] using
    TProof.specialize₄! h (fv' 0) (fv' 1) (fv' (1+1)) (fv' (1+1+1))

theorem preserve_functional (base : 𝗭 ⊆ T) (P : Frm 1) (hp : P.shift = P)
    (h : U ⊢ functional P) : U ⊢ functional (nextGraph P ⌜increment⌝) := by
  simp only [functional, nextGraph, Bootstrapping.Semiformula.substs_ex]
  apply eliminate
  rw [Bootstrapping.Semiformula.shift_imp, Bootstrapping.Semiformula.shift_exs]
  apply C_swap
  apply eliminate
  rw [Bootstrapping.Semiformula.shift_imp]
  apply CC_of_CK
  simp [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs,
    Bootstrapping.Semiformula.substs_substs, SemitermVec.q, hp, closed_shift]
  refine C_trans ?_ (succ_agree base)
  apply CK_of_C_of_C
  · exact C_trans (CK_of_C_of_C (C_trans and₁ and₁) (C_trans and₂ and₁)) (CK_of_CC h)
  · exact CK_of_C_of_C (C_trans and₁ and₂) (C_trans and₂ and₂)

theorem number_shift (x : V) : (numberFormula x).shift = numberFormula x := by
  apply Bootstrapping.Semiformula.ext
  exact (number_closed x).shift_eq

theorem number_functional (base : 𝗭 ⊆ T) (x : V) :
    U ⊢ functional (numberFormula x) := by
  rw [TProvable.iff_provable]
  induction x using ISigma1.sigma1_succ_induction
  · simp only [functional, Bootstrapping.Semiformula.val_imp,
      Bootstrapping.Semiformula.val_substs, numberFormula]
    definability
  case zero =>
    have e : numberFormula (0 : V) = ⌜isEmpty⌝ := by
      apply Bootstrapping.Semiformula.ext
      change numCode (0 : V) = _
      rw [← Nat.cast_zero, numCode_quote]
      rfl
    rw [e]
    exact TProvable.iff_provable.mp (initial base)
  case succ x ih =>
    have e : numberFormula (x+1) = nextGraph (numberFormula x) ⌜increment⌝ :=
      Bootstrapping.Semiformula.ext (next_val x).symm
    rw [e]
    exact TProvable.iff_provable.mp (preserve_functional base _ (number_shift x)
      (TProvable.iff_provable.mpr ih))

def transport (A : SetTheorySemisentence 1) : SetTheorySentence :=
  ∀¹ ∀¹ ((same ⋏ (A ⇜ ![#0])) 🡒 (A ⇜ ![#1]))

theorem transport_proof (A : SetTheorySemisentence 1) : 𝗭 ⊢ transport A := by
  apply SetTheory.complete.{0}
  intro M _ _ _
  simp [transport, same]

theorem transport_internal (base : 𝗭 ⊆ T) (A : SetTheorySemisentence 1) :
    U ⊢ ((⌜same⌝ : Frm 2).subst ![fv' 0, fv' 1] ⋏ (⌜A⌝ : Frm 1).subst ![fv' 0]) 🡒
      (⌜A⌝ : Frm 1).subst ![fv' 1] := by
  have h : U ⊢ ⌜transport A⌝ :=
    internal_provable_of_outer_provable (Axiomatized.weakening base (transport_proof A))
  simp only [transport, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply,
    LCWQIsoGödelQuote.and, typed_sub] at h
  simpa [Bootstrapping.Semiformula.substs_substs] using
    TProof.specialize₂! h (fv' 0) (fv' 1)

theorem application_to_free (base : 𝗭 ⊆ T) (A : SetTheorySemisentence 1) (x : V) :
    U ⊢ (∃¹ (numberFormula x ⋏ (⌜A⌝ : Frm 1))) 🡒
      (numberFormula x).subst ![fv' 0] 🡒 (⌜A⌝ : Frm 1).subst ![fv' 0] := by
  let P := numberFormula x
  let Q := (⌜A⌝ : Frm 1)
  change U ⊢ (∃¹ (P ⋏ Q)) 🡒 P.subst ![fv' 0] 🡒 Q.subst ![fv' 0]
  have hp : P.shift = P := number_shift _
  have hq : Q.shift = Q := closed_shift _
  apply eliminate
  simp [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs, hp, hq]
  apply CC_of_CK
  refine C_trans ?_ (transport_internal base A)
  apply CK_of_C_of_C
  · exact C_trans (CK_of_C_of_C (C_trans and₁ and₁) and₂) (CK_of_CC (number_functional base x))
  · exact C_trans and₁ and₂

theorem application_open (base : 𝗭 ⊆ T) (A : SetTheorySemisentence 1) (x : V) :
    Provable T (application A x) ↔
      U ⊢ (numberFormula x).subst ![fv' 0] 🡒 (⌜A⌝ : Frm 1).subst ![fv' 0] := by
  let P := numberFormula x
  let Q := (⌜A⌝ : Frm 1)
  change Provable T (∃¹ (P ⋏ Q)).val ↔ U ⊢ P.subst ![fv' 0] 🡒 Q.subst ![fv' 0]
  rw [← tprovable_iff_provable]
  have hp : P.shift = P := number_shift _
  have hq : Q.shift = Q := closed_shift _
  constructor
  · exact mdp (application_to_free base A x)
  · intro h
    have hn : U ⊢ ∃¹ (P ⋏ ⌜dom0⌝) :=
      TProvable.iff_provable.mpr (number_provable base x)
    refine mdp ?_ hn
    apply eliminate
    rw [Bootstrapping.Semiformula.shift_exs]
    refine C_trans ?_ (introduce _ (fv' 0))
    simp [Bootstrapping.Semiformula.free, hp, hq]
    exact CK_of_C_of_C and₁ (C_trans and₁ h)

end Cardinals.Triples.UniformOmega
end
