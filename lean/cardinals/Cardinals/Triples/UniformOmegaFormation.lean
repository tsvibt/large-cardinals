module

public import Cardinals.Triples.UniformOmegaResidual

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
variable {x y z : V} {Q R S : SetTheorySemisentence 1} {P : SetTheorySemisentence 3}

def formRule (P : SetTheorySemisentence 3) (Q R S : SetTheorySemisentence 1) : SetTheorySentence :=
  ∀¹ ∀¹ ∀¹ ((((dom0 ⇜ ![#0]) ⋏ ((dom0 ⇜ ![#1]) ⋏ (dom0 ⇜ ![#2]))) ⋏
    (P ⋏ ((Q ⇜ ![#0]) ⋏ (R ⇜ ![#1])))) 🡒 (S ⇜ ![#2]))

theorem check_mix (base : 𝗭 ⊆ T) (p : Computes P x y z T)
    (hx : Checks T x Q) (hy : Checks T y R)
    (h : ∀ (W : World) (a b c : W.N), (W.carrier ⊧/![a.val,b.val,c.val] P) →
       (W.carrier ⊧/![a.val] Q) → (W.carrier ⊧/![b.val] R) →
       (W.carrier ⊧/![c.val] S)) : Checks T z S := by
  have ext : 𝗭 ⊢ formRule P Q R S := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    let W : World := ⟨M,inferInstance,inferInstance,inferInstance⟩
    simp [formRule, dom0, show translation.domain = Omega.domain from rfl, Omega.domain,
      Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq]
    intro c b a ha hb hc hp ta tb
    exact h W ⟨a,(dom_iff _).mpr ha⟩ ⟨b,(dom_iff _).mpr hb⟩ ⟨c,(dom_iff _).mpr hc⟩ hp ta tb
  have d := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base ext)
  simp only [formRule, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply,
    LCWQIsoGödelQuote.and, typed_sub] at d
  rw [Checks, ← tprovable_iff_provable]
  apply withNumber base x
  apply withNumber base y
  simp only [shift_one, shift_numAt, Bootstrapping.Semiformula.shift_and]
  refine C_trans (CK_of_C_of_C
    (CK_of_C_of_C (C_trans (C_trans and₁ and₂) (numAt_mem base x _))
      (CK_of_C_of_C (C_trans and₂ (numAt_mem base y _))
        (C_trans (C_trans and₁ and₁) (numAt_mem base z _))))
    (CK_of_C_of_C (p.use (C_trans and₁ and₂) and₂ (C_trans and₁ and₁))
      (CK_of_C_of_C (C_trans (C_trans and₁ and₂) (hx.use _)) (C_trans and₂ (hy.use _))))) ?_
  simpa [atOne, atThree, Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead, Matrix.vecTail] using TProof.specialize₃! d (fv' (0+1)) (fv' 0) (fv' (0+1+1))


theorem check_input (base : 𝗭 ⊆ T) (x : V) : Checks T x dom0 :=
  TProvable.iff_provable.mp (numAt_mem base x 0)

def shifted : SetTheorySemisentence 1 :=
  translation.translate “x. ∃ t, !(isUTerm ℒₒᵣ).sigma t ∧ !(termBShiftGraph ℒₒᵣ) x t”

theorem shifted_iff (W : World) (x : W.N) :
    (W.carrier ⊧/![x.val] shifted) ↔ ∃ t, IsUTerm ℒₒᵣ t ∧ x = termBShift ℒₒᵣ t := by
  have h := DirectTranslation.Model.evalb_singleton_translate_iff (π := translation)
    (φ := (“x. ∃ t, !(isUTerm ℒₒᵣ).sigma t ∧ !(termBShiftGraph ℒₒᵣ) x t” :
      ArithmeticSemisentence 1)) (x := x)
  rw [Triples.Internal.same] at h
  simpa [shifted] using h

theorem produces_var (base : 𝗭 ⊆ T) (x y : V) :
    Produces T x y (^#x) (fun _ a _ => ^#a) := by
  simpa only [qqBvar, Nat.cast_zero] using Produces.succ base
    (Produces.paired base (produces_const T x y 0) (produces_left base x y))

theorem produces_free (base : 𝗭 ⊆ T) (x y : V) :
    Produces T x y (^&x) (fun _ a _ => ^&a) := by
  simpa only [qqFvar, Nat.cast_one] using Produces.succ base
    (Produces.paired base (produces_const T x y 1) (produces_left base x y))

theorem checks_var (base : 𝗭 ⊆ T) (x : V) :
    Checks T (^#x) validTerm ∧ Checks T (termBShift ℒₒᵣ (^#x)) shifted := by
  constructor
  · obtain ⟨P,p,h⟩ := produces_var base x x
    refine check_mix base p (check_input base x) (check_input base x) ?_
    intro W a b c hp _ _
    rw [validTerm_iff, h W a b c hp]
    simp
  · rw [termBShift_bvar]
    obtain ⟨P,p,h⟩ := Produces.comp base (Produces.succ base (produces_left base x x))
      (produces_left base x x) (produces_var base (x+1) x)
    refine check_mix base p (check_input base x) (check_input base x) ?_
    intro W a b c hp _ _
    rw [shifted_iff, h W a b c hp]
    exact ⟨^#a, by simp, by simp⟩

theorem checks_free (base : 𝗭 ⊆ T) (x : V) :
    Checks T (^&x) validTerm ∧ Checks T (termBShift ℒₒᵣ (^&x)) shifted := by
  obtain ⟨P,p,h⟩ := produces_free base x x
  rw [termBShift_fvar]
  constructor
  · refine check_mix base p (check_input base x) (check_input base x) ?_
    intro W a b c hp _ _
    rw [validTerm_iff, h W a b c hp]
    simp
  · refine check_mix base p (check_input base x) (check_input base x) ?_
    intro W a b c hp _ _
    rw [shifted_iff, h W a b c hp]
    exact ⟨^&a, by simp, by simp⟩

end Cardinals.Triples.UniformOmega
end
