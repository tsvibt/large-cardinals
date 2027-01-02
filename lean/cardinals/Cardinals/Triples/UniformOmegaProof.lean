module

public import Cardinals.Triples.UniformOmegaReflection

/-! Internal proof rules and numeral witnesses for the direct comparison. -/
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

theorem eliminate {P : Frm 1} {C : Frm 0} (h : U ⊢ P.free 🡒 C.shift) :
    U ⊢ (∃¹ P) 🡒 C := by
  obtain ⟨d⟩ := h
  refine ⟨?_⟩
  rw [Bootstrapping.Semiformula.imp_def, Bootstrapping.Semiformula.neg_ex]
  apply TDerivation.or
  apply TDerivation.all
  rw [Bootstrapping.Semiformula.imp_def] at d
  simpa [Bootstrapping.Semiformula.free] using! TDerivation.orInv d

theorem introduce (P : Frm 1) (t : Bootstrapping.Term V ℒₛₑₜ) :
    U ⊢ P.subst ![t] 🡒 ∃¹ P := by
  refine ⟨?_⟩
  rw [Bootstrapping.Semiformula.imp_def]
  apply TDerivation.or
  apply TDerivation.rotate₁
  apply TDerivation.exs t
  apply TDerivation.em (P.subst ![t])

def nextGraph (P : Frm 1) (I : Frm 2) : Frm 1 :=
  ∃¹ (P.subst ![bv' 0] ⋏ I)

def forward (D : Frm 1) (I : Frm 2) : Frm 1 :=
  ∃¹ (I.subst ![bv' 1, bv' 0] ⋏ D.subst ![bv' 0])

theorem advance (P D : Frm 1) (I : Frm 2)
    (step : U ⊢ ∀¹ (D 🡒 forward D I)) :
    U ⊢ (∃¹ (P ⋏ D)) 🡒 ∃¹ (nextGraph P I ⋏ D) := by
  apply eliminate
  have h : U ⊢ (D 🡒 forward D I).shift.subst ![fv' 0] :=
    Nonempty.map (fun d => TProof.specialize_shift d (fv' 0)) step
  rw [Bootstrapping.Semiformula.shift_imp, Bootstrapping.Semiformula.substs_imp] at h
  rw [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_and,
      Bootstrapping.Semiformula.substs_and]
  refine C_trans (CK_of_C_of_C (C_trans and₂ h) and₁) ?_
  apply CK_of_CC
  rw [forward, Bootstrapping.Semiformula.shift_exs, Bootstrapping.Semiformula.substs_ex]
  apply eliminate
  rw [Bootstrapping.Semiformula.shift_imp]
  apply CC_of_CK
  simp only [Bootstrapping.Semiformula.shift_exs, Bootstrapping.Semiformula.shift_and]
  refine C_trans ?_ (introduce _ (fv' 0))
  simp only [Bootstrapping.Semiformula.substs_and]
  apply CK_of_C_of_C
  · simp only [nextGraph, Bootstrapping.Semiformula.shift_exs, Bootstrapping.Semiformula.substs_ex]
    refine C_trans ?_ (introduce _ (fv' 1))
    simp [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs,
      Bootstrapping.Semiformula.substs_substs, SemitermVec.q]
    exact CK_of_C_of_C and₂ (C_trans and₁ and₁)
  · simp [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs,
      Bootstrapping.Semiformula.substs_substs, SemitermVec.q]
    exact C_trans and₁ and₂

def successorSentence : SetTheorySentence :=
  ∀¹ (dom0 🡒 ∃¹ ((increment ⇜ ![#1, #0]) ⋏ (dom0 ⇜ ![#0])))

theorem successor_proof : 𝗭 ⊢ successorSentence := by
  apply SetTheory.complete.{0}
  intro M _ _ _
  simp [successorSentence, dom0, show translation.domain = Omega.domain from rfl,
    Omega.domain, Semiformula.Operator.val, increment, Semiformula.Operator.Mem.sentence_eq]
  exact fun _ h => ω_succ_closed h

theorem zero_proof : 𝗭 ⊢ ∃¹ (isEmpty ⋏ dom0) := by
  apply SetTheory.complete.{0}
  intro M _ _ _
  simp [dom0, show translation.domain = Omega.domain from rfl, Omega.domain,
    Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq]

theorem successor_internal (base : 𝗭 ⊆ T) :
    U ⊢ ∀¹ ((⌜dom0⌝ : Frm 1) 🡒 forward ⌜dom0⌝ ⌜increment⌝) := by
  have h : U ⊢ ⌜successorSentence⌝ :=
    tprovable_tquote_iff_provable_quote_sentence.mpr
      (internalize_provability (Axiomatized.weakening base successor_proof))
  have e : (⌜successorSentence⌝ : Frm 0) =
      ∀¹ ((⌜dom0⌝ : Frm 1) 🡒 forward ⌜dom0⌝ ⌜increment⌝) := by
    simp only [successorSentence, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply,
      LCWQIsoGödelQuote.exs, LCWQIsoGödelQuote.and, forward]
    have a : (⌜(increment ⇜ ![#1, #0] : SetTheorySemisentence 2)⌝ : Frm 2) =
        (⌜increment⌝ : Frm 2).subst ![bv' 1, bv' 0] := by
      apply Bootstrapping.Semiformula.ext
      exact subst_quote increment ![#1, #0]
    have b : (⌜(dom0 ⇜ ![#0] : SetTheorySemisentence 2)⌝ : Frm 2) =
        (⌜dom0⌝ : Frm 1).subst ![bv' 0] := by
      apply Bootstrapping.Semiformula.ext
      exact subst_quote dom0 ![#0]
    rw [a, b]
  rwa [← e]

instance num_definable : 𝚺ᴬ₁-Function₁ (numCode : V → V) :=
  numCode_defined.to_definable

theorem number_closed (x : V) : (ℒₛₑₜ).IsSemisentence 1 (numCode x) := by
  induction x using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    rw [← Nat.cast_zero, numCode_quote]
    simpa using Language.IsSemisentence.quote (V := V) (Iteration.number 0)
  case succ x ih =>
    rw [numCode_succ, wrap, Language.IsSemisentence.exs_iff, Language.IsSemisentence.and_iff]
    have h := ih.isSemiformula
    exact ⟨.of_shift_eq ⟨h.isUFormula, h.bv_le.trans (by simp)⟩ ih.shift_eq,
      by simpa [one_add_one_eq_two] using Language.IsSemisentence.quote (V := V) increment⟩

def numberFormula (x : V) : Frm 1 :=
  ⟨numCode x, by simpa using (number_closed x).isSemiformula⟩

theorem next_val (x : V) :
    (nextGraph (numberFormula x) ⌜increment⌝).val = numCode (x+1) := by
  rw [numCode_succ]
  change wrap (subst ℒₛₑₜ ?[^#0] (numCode x)) ⌜increment⌝ = _
  rw [subst_eq_self (number_closed x).isSemiformula (by simp) (by simp)]

theorem number_provable (base : 𝗭 ⊆ T) (x : V) :
    Provable T (application dom0 x) := by
  induction x using ISigma1.sigma1_succ_induction
  · unfold application wrap
    definability
  case zero =>
    rw [← Nat.cast_zero, application_quote]
    exact internalize_provability (Axiomatized.weakening base zero_proof)
  case succ x ih =>
    have h : U ⊢ ∃¹ (numberFormula x ⋏ ⌜dom0⌝) := TProvable.iff_provable.mpr ih
    have d := mdp (advance (numberFormula x) _ _ (successor_internal base)) h
    have a := TProvable.iff_provable.mp d
    rw [Bootstrapping.Semiformula.val_exs, Bootstrapping.Semiformula.val_and, next_val] at a
    exact a

end Cardinals.Triples.UniformOmega
end
