module

public import Cardinals.Triples.UniformWidthTruth
public import Cardinals.Triples.UniformWidthInvariant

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

variable {p q : V}

theorem true_at (base : 𝗭 ⊆ T) (i j : V) :
    U ⊢ (atOne dom0 i ⋏ numAt ^⊤ j) 🡒 atTwo truthAt i j := by
  let n := Encodable.encode (⊤ : ArithmeticSentence)
  have en : (n : V) = ^⊤ := by rw [← Sentence.quote_eq_encode]; rfl
  have e (W : World) : (n : W.N) = ^⊤ := by rw [← Sentence.quote_eq_encode]; rfl
  have ext : 𝗭 ⊢ ∀¹ ∀¹ (((dom0 ⇜ ![#0]) ⋏ (Iteration.number n ⇜ ![#1])) 🡒 truthAt) := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    let W : World := ⟨M,inferInstance,inferInstance,inferInstance⟩
    suffices ∀ i : M, i ∈ ω → (M ⊧/![i,ofNat n] truthAt) by
      simpa [dom0, show translation.domain = Omega.domain from rfl, Omega.domain,
        Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq] using this
    intro y hy
    have z := (truthAt_iff W ⟨y,(dom_iff _).mpr hy⟩ (n : W.N))
    rw [numeral_value, e] at z
    exact z.mpr (BoundedSatisfied.verum _)
  have d := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base ext)
  simp only [LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply, LCWQIsoGödelQuote.and, typed_sub] at d
  have a : numberFormula (n : V) = ⌜Iteration.number n⌝ :=
    Bootstrapping.Semiformula.ext (numCode_quote _)
  rw [← en, numAt, a]
  simpa [atOne, atTwo, Bootstrapping.Semiformula.substs_substs] using
    TProof.specialize₂! d (fv' i) (fv' j)

theorem good_top (base : 𝗭 ⊆ T) : Good T (^⊤ : V) := by
  apply Good.make
  intro n v e a C _ _ f ha _
  exact C_trans (CK_of_C_of_C f.dom ha) (true_at base e a)

theorem good_bot (T : SetTheory) [T.Presentation 𝚺 1] : Good T (^⊥ : V) := by
  apply Good.make
  intro n v e a C hp _ f _ hd
  have g : body hp f.vars = ⊥ := by
    apply Bootstrapping.Semiformula.ext
    simp [body,direct_falsum]
  rw [g] at hd
  exact C_trans hd efq

theorem good_and (base : 𝗭 ⊆ T) (gp : Good T p) (gq : Good T q) : Good T (p ^⋏ q) := by
  apply Good.make
  intro n v e a C hp hb f ha hd
  obtain ⟨u,w⟩ := Language.IsSemisentence.and_iff.mp hp
  obtain ⟨bu,bw⟩ := IsBounded.and_iff.mp hb
  have su := u.isSemiformula.isUFormula
  have sw := w.isSemiformula.isUFormula
  have g : body hp f.vars = body u f.vars ⋏ body w f.vars := by
    apply Bootstrapping.Semiformula.ext
    simp only [body, direct_and n su sw, substs_and (direct_typed u.isSemiformula).isUFormula
      (direct_typed w.isSemiformula).isUFormula,Bootstrapping.Semiformula.val_and]
  rw [g] at hd
  obtain ⟨P,h,r⟩ := produces_and base p q
  apply withNumber base p
  apply withNumber base q
  have z := TProof.shift! (TProof.shift! (CK_of_C_of_C ha hd))
  simp only [Bootstrapping.Semiformula.shift_imp, Bootstrapping.Semiformula.shift_and,
    shift_numAt, shift_two, shift_body] at z ⊢
  let B := (C.shift.shift ⋏ numAt p (0+1)) ⋏ numAt q 0
  have hf : Frame T B n (up n (up n v)) (e+1+1) := f.shift.shift.weaken (C_trans and₁ and₁)
  have dx : U ⊢ B 🡒 numAt p (0+1) := C_trans and₁ and₂
  have dy : U ⊢ B 🡒 numAt q 0 := and₂
  have dz := C_trans (show U ⊢ B 🡒 C.shift.shift from C_trans and₁ and₁) z
  refine C_trans (boolean_intro base h (checks_bounded base bu su) (checks_bounded base bw sw)
    dx dy (C_trans dz and₁) hf.dom ?_) (vec_and_internal base r _ _ _ _)
  exact CK_of_C_of_C (gp.use u bu hf dx (C_trans dz (C_trans and₂ and₁)))
    (gq.use w bw hf dy (C_trans dz (C_trans and₂ and₂)))

theorem good_or (base : 𝗭 ⊆ T) (gp : Good T p) (gq : Good T q) : Good T (p ^⋎ q) := by
  apply Good.make
  intro n v e a C hp hb f ha hd
  obtain ⟨u,w⟩ := Language.IsSemisentence.or_iff.mp hp
  obtain ⟨bu,bw⟩ := IsBounded.or_iff.mp hb
  have su := u.isSemiformula.isUFormula
  have sw := w.isSemiformula.isUFormula
  have g : body hp f.vars = body u f.vars ⋎ body w f.vars := by
    apply Bootstrapping.Semiformula.ext
    simp only [body, direct_or n su sw, substs_or (direct_typed u.isSemiformula).isUFormula
      (direct_typed w.isSemiformula).isUFormula,Bootstrapping.Semiformula.val_or]
  rw [g] at hd
  obtain ⟨P,h,r⟩ := produces_or base p q
  apply withNumber base p
  apply withNumber base q
  have z := TProof.shift! (TProof.shift! (CK_of_C_of_C ha hd))
  simp only [Bootstrapping.Semiformula.shift_imp, Bootstrapping.Semiformula.shift_and,
    Bootstrapping.Semiformula.shift_or, shift_numAt, shift_two, shift_body] at z ⊢
  let B := (C.shift.shift ⋏ numAt p (0+1)) ⋏ numAt q 0
  have hf : Frame T B n (up n (up n v)) (e+1+1) := f.shift.shift.weaken (C_trans and₁ and₁)
  have dx : U ⊢ B 🡒 numAt p (0+1) := C_trans and₁ and₂
  have dy : U ⊢ B 🡒 numAt q 0 := and₂
  have dz := C_trans (show U ⊢ B 🡒 C.shift.shift from C_trans and₁ and₁) z
  refine C_trans (boolean_intro base h (checks_bounded base bu su) (checks_bounded base bw sw)
    dx dy (C_trans dz and₁) hf.dom ?_) (vec_or_internal base r _ _ _ _)
  exact C_trans (CK_of_C_of_C C_id (C_trans dz and₂))
    (or_under (gp.use u bu (hf.weaken and₁) (C_trans and₁ dx) and₂)
      (gq.use w bw (hf.weaken and₁) (C_trans and₁ dy) and₂))

end Cardinals.Triples.UniformWidth
end
