module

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

def variableRule (P : SetTheorySemisentence 3) : SetTheorySentence :=
  ∀¹ ∀¹ ∀¹ ∀¹ ∀¹ (((((dom0 ⇜ ![#0]) ⋏ (dom0 ⇜ ![#1])) ⋏
    ((dom0 ⇜ ![#2]) ⋏ ((dom0 ⇜ ![#3]) ⋏ (dom0 ⇜ ![#4])))) ⋏
    ((P ⇜ ![#0,#0,#1]) ⋏ (entry ⇜ ![#2,#3,#0]))) 🡒
      ((same ⇜ ![#4,#2]) 🡘 (valueAt ⇜ ![#4,#3,#1])))

theorem variable_internal (base : 𝗭 ⊆ T) {P : SetTheorySemisentence 3}
    (h : ∀ (W : World) (a b c : W.N), (W.carrier ⊧/![a.val,b.val,c.val] P) →
      c = ^#a) (j a y e k : V) :
    U ⊢ ((((atOne dom0 j ⋏ atOne dom0 a) ⋏
      (atOne dom0 y ⋏ (atOne dom0 e ⋏ atOne dom0 k))) ⋏
      (atThree P j j a ⋏ atThree entry y e j)) 🡒
      (atTwo same k y 🡘 atThree valueAt k e a)) := by
  have th : 𝗭 ⊢ variableRule P := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    let W : World := ⟨M,inferInstance,inferInstance,inferInstance⟩
    simp [variableRule, dom0, show translation.domain = Omega.domain from rfl, Omega.domain,
      Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq, same]
    intro r v u t i hi ht hu hv hr hp he
    let I : W.N := ⟨i,(dom_iff _).mpr hi⟩
    let A : W.N := ⟨t,(dom_iff _).mpr ht⟩
    let Y : W.N := ⟨u,(dom_iff _).mpr hu⟩
    let E : W.N := ⟨v,(dom_iff _).mpr hv⟩
    let K : W.N := ⟨r,(dom_iff _).mpr hr⟩
    rw [valueAt_iff W K E A,h W I I A hp,termVal_bvar,← (entry_iff W Y E I).mp he,
      Omega.Internal.eq_iff_val]
    rfl
  have g := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base th)
  simp only [variableRule, LogicalConnective.iff, LCWQIsoGödelQuote.all,
    LCWQIsoGödelQuote.imply, LCWQIsoGödelQuote.and, typed_sub] at g
  simpa [atOne, atTwo, atThree, LogicalConnective.iff, Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead, Matrix.vecTail] using specFive g j a y e k

theorem same_code : (⌜same⌝ : V) = outputEq (^#1) := by
  have h := term_quote (V := V) (#0 : ClosedSemiterm ℒₒᵣ 1)
  rw [Semiterm.empty_quote_bvar,term_bvar] at h
  simpa only [Fin.val_zero,Nat.cast_zero,zero_add] using! h.symm

theorem variable_open {n v j y : V} (ht : IsSemiterm ℒₒᵣ n (^#j))
    (hv : Vars n v) (h : v.[j] = ^&y) (k : V) :
    atVar (graphAt ht hv) k = atTwo same k y := by
  have he : (ℒₛₑₜ).IsRel (2 : V) 0 := by
    simpa using (isRel_quote_quote (V := V) (L := ℒₛₑₜ) (k := 2) (x := 0)).mpr ⟨.eq, rfl⟩
  apply Bootstrapping.Semiformula.ext
  rw [graphAt,hole_at,term_bvar,outputEq,substs_rel he (by simp),
    termSubstVec_cons₂ (by simp) (by simp), termSubst_bvar,termSubst_bvar,
    nth_adjoin_zero,nth_adjoin_succ,h]
  change _ = subst ℒₛₑₜ ?[^&k,^&y] ⌜same⌝
  rw [same_code,outputEq]
  rw [substs_rel he (by simp),termSubstVec_cons₂ (by simp) (by simp),
    termSubst_bvar,termSubst_bvar,nth_adjoin_zero,nth_adjoin_one,nth_adjoin_zero]

theorem variable_good (base : 𝗭 ⊆ T) (j : V) : GoodTerm T (^#j) := by
  apply GoodTerm.make
  intro n v e a k C ht _ f ha hk
  obtain ⟨y,r,s⟩ := f.get j (IsSemiterm.bvar.mp ht)
  obtain ⟨P,d,h⟩ := produces_var base j j
  rw [variable_open ht f.vars r]
  apply withNumber base j
  have g := TProof.shift! (CK_of_C_of_C (CK_of_C_of_C ha s) (CK_of_C_of_C f.dom hk))
  simp only [Bootstrapping.Semiformula.shift_imp, Bootstrapping.Semiformula.shift_and,
    Bootstrapping.Semiformula.shift_iff, shift_numAt, shift_one, shift_two, shift_three,
    shift_reads] at g ⊢
  refine C_trans (CK_of_C_of_C (C_trans and₁ g) and₂) ?_
  refine C_trans ?_ (variable_internal base h 0 (a+1) (y+1) (e+1) (k+1))
  have go : ∀ {B : Frm 0}, (U ⊢ B 🡒 numAt j 0) →
      (U ⊢ B 🡒 numAt (^#j) (a+1)) → (U ⊢ B 🡒 atOne dom0 (y+1) ⋏ reads j (y+1) (e+1)) →
      (U ⊢ B 🡒 atOne dom0 (e+1) ⋏ atOne dom0 (k+1)) →
      U ⊢ B 🡒 (((atOne dom0 0 ⋏ atOne dom0 (a+1)) ⋏ (atOne dom0 (y+1) ⋏
       (atOne dom0 (e+1) ⋏ atOne dom0 (k+1)))) ⋏
       (atThree P 0 0 (a+1) ⋏ atThree entry (y+1) (e+1) 0)) := by
    intro B hj ht' hy he
    exact CK_of_C_of_C (CK_of_C_of_C (CK_of_C_of_C (C_trans hj (numAt_mem base j _))
      (C_trans ht' (numAt_mem base _ _))) (CK_of_C_of_C (C_trans hy and₁) he))
      (CK_of_C_of_C (d.use hj hj ht') (read_at (C_trans hy and₂) hj))
  exact go and₂ (C_trans and₁ (C_trans and₁ and₁)) (C_trans and₁ (C_trans and₁ and₂))
    (C_trans and₁ and₂)

theorem null_internal (base : 𝗭 ⊆ T) (z : ℕ) (f : (ℒₒᵣ).Func 0)
    (h : ∀ (W : World) (r e : W.N), (W.carrier ⊧/![r.val] (constant f)) ↔
      r = termVal e (z : W.N)) (a e k : V) :
    U ⊢ (numAt (z : V) a ⋏ (atOne dom0 e ⋏ atOne dom0 k)) 🡒
      (atOne (constant f) k 🡘 atThree valueAt k e a) := by
  have th : 𝗭 ⊢ ∀¹ ∀¹ ∀¹ (((Iteration.number z ⇜ ![#0]) ⋏
      ((dom0 ⇜ ![#1]) ⋏ (dom0 ⇜ ![#2]))) 🡒
      ((constant f ⇜ ![#2]) 🡘 (valueAt ⇜ ![#2,#1,#0]))) := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    let W : World := ⟨M,inferInstance,inferInstance,inferInstance⟩
    suffices ∀ r y : M, y ∈ ω → r ∈ ω →
        ((M ⊧/![r] (constant f)) ↔ (M ⊧/![r,y,ofNat z] valueAt)) by
      simpa [dom0, show translation.domain = Omega.domain from rfl, Omega.domain,
        Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq] using this
    intro r y hy hr
    let E : W.N := ⟨y,(dom_iff _).mpr hy⟩
    let R : W.N := ⟨r,(dom_iff _).mpr hr⟩
    have g := (h W R E).trans (valueAt_iff W R E (z : W.N)).symm
    rw [numeral_value] at g
    exact g
  have g := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base th)
  simp only [LogicalConnective.iff, LCWQIsoGödelQuote.all,
    LCWQIsoGödelQuote.imply, LCWQIsoGödelQuote.and, typed_sub] at g
  have eq : numberFormula (z : V) = ⌜Iteration.number z⌝ :=
    Bootstrapping.Semiformula.ext (numCode_quote _)
  simpa [numAt, eq, atOne, atThree, LogicalConnective.iff,
    Bootstrapping.Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail] using
    TProof.specialize₃! g (fv' a) (fv' e) (fv' k)

theorem null_good (base : 𝗭 ⊆ T) (z : ℕ) (o : (ℒₒᵣ).Func 0)
    (eq : ∀ n : V, term n z = ⌜constant o⌝)
    (h : ∀ (W : World) (r e : W.N), (W.carrier ⊧/![r.val] (constant o)) ↔
      r = termVal e (z : W.N)) : GoodTerm T (z : V) := by
  apply GoodTerm.make
  intro n v e a k C ht _ f ha hk
  have g : atVar (graphAt ht f.vars) k = atOne (constant o) k := by
    apply Bootstrapping.Semiformula.ext
    rw [graphAt,hole_at,eq,shrink_one (Sentence.quote_isSemiformul₁ _)
      ((f.vars.cons k).typed 0) (by simp),nth_adjoin_zero]
    rfl
  rw [g]
  exact C_trans (CK_of_C_of_C ha (CK_of_C_of_C f.dom hk)) (null_internal base z o h a e k)

theorem zero_good (base : 𝗭 ⊆ T) : GoodTerm T (𝟎 : V) := by
  apply null_good base 𝟎 .zero
  · intro n
    rw [qqZero_eq_qqFunc,term_nullary n LOR_func_zeroIndex (by simp),ite_eq_left (by rfl)]
  · intro W r e
    simp [constant,show translation.func .zero = graph .zero from rfl, graph,
      Semiformula.Operator.val,Omega.Internal.eq_iff_val,Omega.Internal.val_zero,zero_def]

theorem one_good (base : 𝗭 ⊆ T) : GoodTerm T (𝟏 : V) := by
  apply null_good base 𝟏 .one
  · intro n
    rw [qqOne_eq_qqFunc,term_nullary n LOR_func_oneIndex (by simp),
      ite_eq_right (by change ((1 : ℕ) : V) ≠ 0; simp)]
  · intro W r e
    simp [constant,show translation.func .one = graph .one from rfl, graph,
      Semiformula.Operator.val,Omega.Internal.eq_iff_val,Omega.Internal.val_one,one_def',succ]

end Cardinals.Triples.UniformWidth
end
