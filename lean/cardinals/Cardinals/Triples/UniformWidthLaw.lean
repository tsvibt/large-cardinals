module

public import Cardinals.Triples.UniformWidthCalls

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

def valueAt : SetTheorySemisentence 3 :=
  translation.translate “r y t. !termValGraph r y t”

def truthAt : SetTheorySemisentence 2 :=
  translation.translate “y b. !boundedSatisfied.sigma y b”

def valueOperand (i j : V) : Frm 1 :=
  (⌜valueAt⌝ : Frm 3).subst ![bv' 0, fv' i, fv' j]

@[simp] theorem shift_valueOperand (i j : V) :
    (valueOperand i j).shift = valueOperand (i+1) (j+1) := by
  simp [valueOperand, Bootstrapping.Semiformula.shift_substs, closed_shift]

theorem valueAt_iff (W : World) (r y t : W.N) :
    (W.carrier ⊧/![r.val,y.val,t.val] valueAt) ↔ r = termVal y t := by
  unfold valueAt
  have h := DirectTranslation.Model.evalb_translate_iff (π := translation)
    (φ := (“r y t. !termValGraph r y t” : ArithmeticSemisentence 3))
    (e := ![r,y,t])
  rw [Triples.Internal.same] at h
  simpa [Matrix.comp_vecCons', Matrix.constant_eq_singleton] using h

theorem truthAt_iff (W : World) (y b : W.N) :
    (W.carrier ⊧/![y.val,b.val] truthAt) ↔ BoundedSatisfied y b := by
  have h := DirectTranslation.Model.evalb_doubleton_translate_iff (π := translation)
    (φ := (“y b. !boundedSatisfied.sigma y b” :
      ArithmeticSemisentence 2)) (x := y) (y := b)
  rw [Triples.Internal.same] at h
  simpa [truthAt] using h

def vec_testPair (R : SetTheorySemisentence 7) : SetTheorySemisentence 5 :=
  ∀¹ ∀¹ ((((dom0 ⇜ ![#0]) ⋏ (valueAt ⇜ ![#0,#5,#2])) ⋏
     (((dom0 ⇜ ![#1]) ⋏ (valueAt ⇜ ![#1,#5,#3])) ⋏ ⊤)) 🡒 R)

def vec_law (P : SetTheorySemisentence 3) (R : SetTheorySemisentence 7)
    (Q : SetTheorySemisentence 5) : SetTheorySentence :=
  ∀¹ ∀¹ ∀¹ ∀¹ ∀¹ (gate P 🡒 (vec_testPair R 🡘 Q))

theorem vec_law_proof {P : SetTheorySemisentence 3} {R : SetTheorySemisentence 7}
    {Q : SetTheorySemisentence 5}
    (h : ∀ (W : World) (a b c y r : W.N),
      (W.carrier ⊧/![a.val,b.val,c.val] P) → IsUTerm ℒₒᵣ a → IsUTerm ℒₒᵣ b →
      ((W.carrier ⊧/![(termVal y a).val,(termVal y b).val,
        a.val,b.val,c.val,y.val,r.val] R) ↔
        (W.carrier ⊧/![a.val,b.val,c.val,y.val,r.val] Q))) :
    𝗭 ⊢ vec_law P R Q := by
  apply SetTheory.complete.{0}
  intro M _ _ _
  let W : World := ⟨M, inferInstance, inferInstance, inferInstance⟩
  suffices ∀ r y c b a : M, (((a ∈ ω ∧ b ∈ ω) ∧ (c ∈ ω ∧ y ∈ ω ∧ r ∈ ω)) ∧
      ((M ⊧/![a,b,c] P) ∧ (M ⊧/![a] validTerm) ∧ (M ⊧/![b] validTerm))) →
      ((∀ v u : M, ((u ∈ ω ∧ (M ⊧/![u,y,a] valueAt)) ∧
        (v ∈ ω ∧ (M ⊧/![v,y,b] valueAt))) → (M ⊧/![u,v,a,b,c,y,r] R)) ↔
        (M ⊧/![a,b,c,y,r] Q)) by
    simpa [vec_law, gate, vec_testPair, dom0, show translation.domain = Omega.domain from rfl,
      Omega.domain, Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq,
      Matrix.comp_vecCons', Matrix.constant_eq_singleton] using this
  rintro r y c b a ⟨⟨⟨ha,hb⟩,hc,hy,hr⟩,hp,ta,tb⟩
  let A : W.N := ⟨a, (dom_iff _).mpr ha⟩
  let B : W.N := ⟨b, (dom_iff _).mpr hb⟩
  let Y : W.N := ⟨y, (dom_iff _).mpr hy⟩
  rw [← h W A B ⟨c, (dom_iff _).mpr hc⟩ Y ⟨r, (dom_iff _).mpr hr⟩ hp
    ((validTerm_iff W A).mp ta) ((validTerm_iff W B).mp tb)]
  constructor
  · intro d
    exact d _ _ ⟨⟨(dom_iff _).mp (termVal Y A).dom, (valueAt_iff W _ Y A).mpr rfl⟩,
      (dom_iff _).mp (termVal Y B).dom, (valueAt_iff W _ Y B).mpr rfl⟩
  · rintro d v u ⟨⟨hu,eu⟩,hv,ev⟩
    have e := (valueAt_iff W ⟨u, (dom_iff _).mpr hu⟩ Y A).mp eu
    have f := (valueAt_iff W ⟨v, (dom_iff _).mpr hv⟩ Y B).mp ev
    rw [← e, ← f] at d
    exact d

def vec_valueRule (P : SetTheorySemisentence 3) (f : (ℒₒᵣ).Func 2) :=
  vec_law P (operation f ⇜ ![#0,#1,#6]) (valueAt ⇜ ![#4,#3,#2])

theorem vec_add_law {P : SetTheorySemisentence 3}
    (h : ∀ (W : World) (a b c : W.N), (W.carrier ⊧/![a.val,b.val,c.val] P) →
      c = a ^+ b) : (𝗭 ⊢ typedRule P) ∧ (𝗭 ⊢ vec_valueRule P .add) := by
  constructor
  · apply typed_proof
    intro W a b c hp ha hb
    rw [h W a b c hp, qqAdd]
    simp [ha, hb]
  · apply vec_law_proof
    intro W a b c y r hp ha hb
    rw [h W a b c hp]
    simp [operation,
      show translation.func .add = graph .add from rfl, graph, Semiformula.Operator.val,
      valueAt_iff, termVal_add ha hb, Omega.Internal.eq_iff_val, Omega.Internal.val_add]

theorem vec_mul_law {P : SetTheorySemisentence 3}
    (h : ∀ (W : World) (a b c : W.N), (W.carrier ⊧/![a.val,b.val,c.val] P) →
      c = a ^* b) : (𝗭 ⊢ typedRule P) ∧ (𝗭 ⊢ vec_valueRule P .mul) := by
  constructor
  · apply typed_proof
    intro W a b c hp ha hb
    rw [h W a b c hp, qqMul]
    simp [ha, hb]
  · apply vec_law_proof
    intro W a b c y r hp ha hb
    rw [h W a b c hp]
    simp [operation,
      show translation.func .mul = graph .mul from rfl, graph, Semiformula.Operator.val,
      valueAt_iff, termVal_mul ha hb, Omega.Internal.eq_iff_val, Omega.Internal.val_mul]

variable {P : SetTheorySemisentence 3} {f : (ℒₒᵣ).Func 2}

theorem vec_value_internal (base : 𝗭 ⊆ T) (d : 𝗭 ⊢ vec_valueRule P f) (a b c i k : V) :
    U ⊢ ready P a b c i k 🡒
      (call (valueOperand i a) (valueOperand i b) (applyOp (operation f) k) 🡘
        atThree valueAt k i c) := by
  have h := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base d)
  simp only [vec_valueRule, vec_law, gate, vec_testPair, LogicalConnective.iff, LCWQIsoGödelQuote.all,
    LCWQIsoGödelQuote.imply, LCWQIsoGödelQuote.and, typed_sub] at h
  simpa [ready, atOne, atThree, call, applyOp, valueOperand, LogicalConnective.iff,
    Bootstrapping.Semiformula.substs_substs, SemitermVec.q,
    Matrix.vecHead, Matrix.vecTail] using specFive h a b c i k

def vec_atomRule (P : SetTheorySemisentence 3) (r : (ℒₒᵣ).Rel 2) :=
  vec_law P (relation r ⇜ ![#0,#1]) (truthAt ⇜ ![#3,#2])

variable {P : SetTheorySemisentence 3} {r : (ℒₒᵣ).Rel 2}

theorem vec_eq_law
    (h : ∀ (W : World) (a b c : W.N), (W.carrier ⊧/![a.val,b.val,c.val] P) →
      c = a ^= b) : 𝗭 ⊢ vec_atomRule P .eq := by
  apply vec_law_proof
  intro W a b c y t hp ha hb
  rw [h W a b c hp]
  simp [relation,
    show translation.rel .eq = Omega.rel .eq from rfl, Omega.rel,
    Semiformula.Operator.val, truthAt_iff, BoundedSatisfied.eq_iff ha hb,
    -DirectTranslation.Model.val_inj_iff, Omega.Internal.eq_iff_val]
  rfl

theorem vec_lt_law
    (h : ∀ (W : World) (a b c : W.N), (W.carrier ⊧/![a.val,b.val,c.val] P) →
      c = a ^< b) : 𝗭 ⊢ vec_atomRule P .lt := by
  apply vec_law_proof
  intro W a b c y t hp ha hb
  rw [h W a b c hp]
  simp [relation,
    show translation.rel .lt = Omega.rel .lt from rfl, Omega.rel,
    Semiformula.Operator.val, truthAt_iff, BoundedSatisfied.lt_iff ha hb,
    Omega.Internal.lt_iff]
  rfl

theorem vec_atom_internal (base : 𝗭 ⊆ T) (d : 𝗭 ⊢ vec_atomRule P r) (a b c i : V) :
    U ⊢ ready P a b c i i 🡒
      (call (valueOperand i a) (valueOperand i b) ⌜relation r⌝ 🡘 atTwo truthAt i c) := by
  have h := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base d)
  simp only [vec_atomRule, vec_law, gate, vec_testPair, LogicalConnective.iff, LCWQIsoGödelQuote.all,
    LCWQIsoGödelQuote.imply, LCWQIsoGödelQuote.and, typed_sub] at h
  have e : (⌜relation r⌝ : Frm 2).subst ![bv' 0,bv' 1] = (⌜relation r⌝ : Frm 2) := by
    apply Bootstrapping.Semiformula.subst_eq_self
    intro j
    exact Fin.cases rfl (fun k => by rw [Fin.fin_one_eq_zero k]; rfl) j
  simpa [ready, atOne, atTwo, atThree, call, valueOperand, LogicalConnective.iff,
    Bootstrapping.Semiformula.substs_substs, SemitermVec.q, e,
    Matrix.vecHead, Matrix.vecTail] using specFive h a b c i i

def vec_dualRule (P : SetTheorySemisentence 3) (r : (ℒₒᵣ).Rel 2) :=
  vec_law P (relation r ⇜ ![#0,#1]) (∼(truthAt ⇜ ![#3,#2]))


theorem vec_ne_law
    (h : ∀ (W : World) (a b c : W.N), (W.carrier ⊧/![a.val,b.val,c.val] P) →
      c = a ^≠ b) : 𝗭 ⊢ vec_dualRule P .eq := by
  apply vec_law_proof
  intro W a b c y t hp ha hb
  rw [h W a b c hp]
  simp [relation,
    show translation.rel .eq = Omega.rel .eq from rfl, Omega.rel,
    Semiformula.Operator.val, truthAt_iff, BoundedSatisfied.neq_iff ha hb,
    -DirectTranslation.Model.val_inj_iff, Omega.Internal.eq_iff_val]
  rfl

theorem vec_nlt_law
    (h : ∀ (W : World) (a b c : W.N), (W.carrier ⊧/![a.val,b.val,c.val] P) →
      c = a ^≮ b) : 𝗭 ⊢ vec_dualRule P .lt := by
  apply vec_law_proof
  intro W a b c y t hp ha hb
  rw [h W a b c hp]
  simp [relation,
    show translation.rel .lt = Omega.rel .lt from rfl, Omega.rel,
    Semiformula.Operator.val, truthAt_iff, BoundedSatisfied.nlt_iff ha hb,
    Omega.Internal.lt_iff]
  rfl

theorem vec_dual_internal (base : 𝗭 ⊆ T) (d : 𝗭 ⊢ vec_dualRule P r) (a b c i : V) :
    U ⊢ ready P a b c i i 🡒
      (call (valueOperand i a) (valueOperand i b) ⌜relation r⌝ 🡘 ∼atTwo truthAt i c) := by
  have h := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base d)
  simp only [vec_dualRule, vec_law, gate, vec_testPair, LogicalConnective.iff, LCWQIsoGödelQuote.all,
    LCWQIsoGödelQuote.imply, LCWQIsoGödelQuote.and, LCWQIsoGödelQuote.neg, typed_sub] at h
  have e : (⌜relation r⌝ : Frm 2).subst ![bv' 0,bv' 1] = (⌜relation r⌝ : Frm 2) := by
    apply Bootstrapping.Semiformula.subst_eq_self
    intro j
    exact Fin.cases rfl (fun k => by rw [Fin.fin_one_eq_zero k]; rfl) j
  simpa [ready, atOne, atTwo, atThree, call, valueOperand, LogicalConnective.iff,
    Bootstrapping.Semiformula.substs_substs, SemitermVec.q, e,
    Matrix.vecHead, Matrix.vecTail] using specFive h a b c i i

end Cardinals.Triples.UniformWidth
end
