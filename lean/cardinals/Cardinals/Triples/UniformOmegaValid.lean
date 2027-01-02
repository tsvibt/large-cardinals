module

public import Cardinals.Triples.UniformOmegaDual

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

def boundedCode : SetTheorySemisentence 1 :=
  translation.translate “x. !isBounded.sigma x ∧ !(isUFormula ℒₒᵣ).sigma x”

theorem boundedCode_iff (W : World) (x : W.N) :
    (W.carrier ⊧/![x.val] boundedCode) ↔ IsBounded x ∧ IsUFormula ℒₒᵣ x := by
  have h := DirectTranslation.Model.evalb_singleton_translate_iff (π := translation)
    (φ := (“x. !isBounded.sigma x ∧ !(isUFormula ℒₒᵣ).sigma x” : ArithmeticSemisentence 1)) (x := x)
  rw [Triples.Internal.same] at h
  simpa [boundedCode] using h

def Checks (T : SetTheory) [T.Presentation 𝚺 1] (x : V) (Q : SetTheorySemisentence 1) :=
  Provable T (numAt x 0 🡒 atOne Q 0).val

variable {x y z : V} {Q : SetTheorySemisentence 1} {P : SetTheorySemisentence 3}

theorem Checks.use (h : Checks T x Q) (i : V) : U ⊢ numAt x i 🡒 atOne Q i := by
  have d : U ⊢ ∀¹ (numberFormula x 🡒 (⌜Q⌝ : Frm 1)) := by
    apply TProof.all!
    rw [Checks, ← tprovable_iff_provable] at h
    simpa [numAt, atOne, Bootstrapping.Semiformula.free, number_shift, closed_shift] using h
  simpa [numAt, atOne] using TProof.specialize! d (fv' i)

theorem checks_term (base : 𝗭 ⊆ T) (hx : IsSemiterm ℒₒᵣ 1 x)
    (sx : termShift ℒₒᵣ x = x) : Checks T x validTerm := by
  rw [Checks, ← tprovable_iff_provable]
  exact (compiled_agrees base hx sx).valid (compiled_shift hx sx) (numAt_mem base x 0) C_id

def checkRule (P : SetTheorySemisentence 3) (Q : SetTheorySemisentence 1) : SetTheorySentence :=
  ∀¹ ∀¹ ∀¹ ((((dom0 ⇜ ![#0]) ⋏ ((dom0 ⇜ ![#1]) ⋏ (dom0 ⇜ ![#2]))) ⋏
    (P ⋏ ((Q ⇜ ![#0]) ⋏ (Q ⇜ ![#1])))) 🡒 (boundedCode ⇜ ![#2]))

theorem checks_node (base : 𝗭 ⊆ T) (p : Computes P x y z T)
    (hx : Checks T x Q) (hy : Checks T y Q)
    (h : ∀ (W : World) (a b c : W.N), (W.carrier ⊧/![a.val,b.val,c.val] P) →
       (W.carrier ⊧/![a.val] Q) → (W.carrier ⊧/![b.val] Q) →
       IsBounded c ∧ IsUFormula ℒₒᵣ c) : Checks T z boundedCode := by
  have ext : 𝗭 ⊢ checkRule P Q := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    let W : World := ⟨M,inferInstance,inferInstance,inferInstance⟩
    simp [checkRule, dom0, show translation.domain = Omega.domain from rfl, Omega.domain,
      Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq]
    intro c b a ha hb hc hp ta tb
    exact (boundedCode_iff W ⟨c,(dom_iff _).mpr hc⟩).mpr
      (h W ⟨a,(dom_iff _).mpr ha⟩ ⟨b,(dom_iff _).mpr hb⟩ _ hp ta tb)
  have d := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base ext)
  simp only [checkRule, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply,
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

theorem checks_rel (base : 𝗭 ⊆ T) (hx : Checks T x validTerm) (hy : Checks T y validTerm)
    (r : (ℒₒᵣ).Rel 2) : Checks T (qqRel (2 : V) ⌜r⌝ ?[x,y]) boundedCode := by
  obtain ⟨P,p,h⟩ := produces_rel base x y (Encodable.encode r)
  refine checks_node base p hx hy ?_
  intro W a b c hp ta tb
  rw [h W a b c hp]
  have hr : (ℒₒᵣ).IsRel (2 : W.N) (Encodable.encode r) := by
    simpa using! codeIn_rel_quote (V := W.N) r
  simp [hr, (validTerm_iff W a).mp ta, (validTerm_iff W b).mp tb]

theorem checks_nrel (base : 𝗭 ⊆ T) (hx : Checks T x validTerm) (hy : Checks T y validTerm)
    (r : (ℒₒᵣ).Rel 2) : Checks T (qqNRel (2 : V) ⌜r⌝ ?[x,y]) boundedCode := by
  obtain ⟨P,p,h⟩ := produces_nrel base x y (Encodable.encode r)
  refine checks_node base p hx hy ?_
  intro W a b c hp ta tb
  rw [h W a b c hp]
  have hr : (ℒₒᵣ).IsRel (2 : W.N) (Encodable.encode r) := by
    simpa using! codeIn_rel_quote (V := W.N) r
  simp [hr, (validTerm_iff W a).mp ta, (validTerm_iff W b).mp tb]

end Cardinals.Triples.UniformOmega
end
