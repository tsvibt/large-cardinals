module

public import Cardinals.Triples.UniformOmegaValid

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

variable {x y z : V} {P : SetTheorySemisentence 3}
variable {A B : Bootstrapping.Semiformula V ℒₛₑₜ 1}

def MatchesAt (T : SetTheory) [T.Presentation 𝚺 1] (x : V) (A : Frm 1) :=
  Provable T (((atOne dom0 0 ⋏ atVar A 0) ⋏ numAt x 1) 🡒 atTwo sat 0 1).val

theorem MatchesAt.tracks (d : MatchesAt T x A) (ha : A.shift = A) : Tracks T x A := by
  have h : U ⊢ ∀¹ ∀¹ ((((⌜dom0⌝ : Frm 1).subst ![bv' 0] ⋏ A.subst ![bv' 0]) ⋏
      (numberFormula x).subst ![bv' 1]) 🡒 (⌜sat⌝ : Frm 2)) := by
    apply TProof.all₂!
    rw [MatchesAt, ← tprovable_iff_provable] at d
    simpa [Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiformula.substs_substs,
      number_shift, closed_shift, ha, atOne, atTwo, atVar, numAt] using d
  intro i j
  simpa [Bootstrapping.Semiformula.substs_substs, atOne, atTwo, atVar, numAt] using
    TProof.specialize₂! h (fv' i) (fv' j)

def booleanRule (P : SetTheorySemisentence 3) (X : SetTheorySemisentence 4) :=
  ∀¹ ∀¹ ∀¹ ∀¹ (((((dom0 ⇜ ![#0]) ⋏ (dom0 ⇜ ![#1])) ⋏
    ((dom0 ⇜ ![#2]) ⋏ (dom0 ⇜ ![#3]))) ⋏
    (((P ⇜ ![#0,#1,#2]) ⋏ ((boundedCode ⇜ ![#0]) ⋏ (boundedCode ⇜ ![#1]))) ⋏ X)) 🡒
      (sat ⇜ ![#3,#2]))

def booleanHyp (P : SetTheorySemisentence 3) (X : Frm 0) (a b c i : V) :=
  (((atOne dom0 a ⋏ atOne dom0 b) ⋏ (atOne dom0 c ⋏ atOne dom0 i)) ⋏
   ((atThree P a b c ⋏ (atOne boundedCode a ⋏ atOne boundedCode b)) ⋏ X))

theorem boolean_intro (base : 𝗭 ⊆ T) (p : Computes P x y z T)
    (hx : Checks T x boundedCode) (hy : Checks T y boundedCode)
    {a b c i : V} {C X : Frm 0}
    (dx : U ⊢ C 🡒 numAt x a) (dy : U ⊢ C 🡒 numAt y b) (dz : U ⊢ C 🡒 numAt z c)
    (hi : U ⊢ C 🡒 atOne dom0 i) (h : U ⊢ C 🡒 X) :
    U ⊢ C 🡒 booleanHyp P X a b c i :=
  CK_of_C_of_C (CK_of_C_of_C
    (CK_of_C_of_C (C_trans dx (numAt_mem base x a)) (C_trans dy (numAt_mem base y b)))
    (CK_of_C_of_C (C_trans dz (numAt_mem base z c)) hi))
    (CK_of_C_of_C (CK_of_C_of_C (p.use dx dy dz)
      (CK_of_C_of_C (C_trans dx (hx.use a)) (C_trans dy (hy.use b)))) h)

theorem or_under {C X Y P Q : Frm 0} (d : U ⊢ C ⋏ X 🡒 P) (e : U ⊢ C ⋏ Y 🡒 Q) :
    U ⊢ C ⋏ (X ⋎ Y) 🡒 P ⋎ Q := by
  apply CK_of_CC
  apply C_swap
  exact left_A_intro (C_swap (CC_of_CK (C_trans d or₁))) (C_swap (CC_of_CK (C_trans e or₂)))

theorem produces_and (base : 𝗭 ⊆ T) (x y : V) :
    Produces T x y (x ^⋏ y) (fun _ a b => a ^⋏ b) := by
  simpa only [qqAnd, Nat.cast_ofNat] using
    Produces.succ base (Produces.paired base (produces_const T x y 4)
      (produces_pair base x y))

theorem and_internal (base : 𝗭 ⊆ T)
    (h : ∀ (W : World) (a b c : W.N), (W.carrier ⊧/![a.val,b.val,c.val] P) →
      c = a ^⋏ b) (a b c i : V) :
    U ⊢ booleanHyp P (atTwo sat i a ⋏ atTwo sat i b) a b c i 🡒 atTwo sat i c := by
  have ext : 𝗭 ⊢ booleanRule P ((sat ⇜ ![#3,#0]) ⋏ (sat ⇜ ![#3,#1])) := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    let W : World := ⟨M,inferInstance,inferInstance,inferInstance⟩
    simp [booleanRule, dom0, show translation.domain = Omega.domain from rfl, Omega.domain,
      Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq]
    intro u w v t ht hv hw hu hp _ _ ha hb
    let A' : W.N := ⟨t,(dom_iff _).mpr ht⟩
    let B' : W.N := ⟨v,(dom_iff _).mpr hv⟩
    let Y : W.N := ⟨u,(dom_iff _).mpr hu⟩
    let Z' : W.N := ⟨w,(dom_iff _).mpr hw⟩
    apply (sat_iff W Y Z').mpr
    rw [h W A' B' Z' hp]
    exact BoundedSatisfied.and_iff.mpr ⟨(sat_iff W Y A').mp ha, (sat_iff W Y B').mp hb⟩
  have d := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base ext)
  simp only [booleanRule, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply,
    LCWQIsoGödelQuote.and, typed_sub] at d
  simpa [booleanHyp, atOne, atTwo, atThree, Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead, Matrix.vecTail] using TProof.specialize₄! d (fv' a) (fv' b) (fv' c) (fv' i)

theorem matches_and (base : 𝗭 ⊆ T) (hx : Checks T x boundedCode) (hy : Checks T y boundedCode)
    (ha : A.shift = A) (hb : B.shift = B) (dx : MatchesAt T x A) (dy : MatchesAt T y B) :
    Checks T (x ^⋏ y) boundedCode ∧ MatchesAt T (x ^⋏ y) (A ⋏ B) := by
  obtain ⟨P,p,h⟩ := produces_and base x y
  constructor
  · refine checks_node base p hx hy ?_
    intro W a b c hp ta tb
    obtain ⟨pa,qa⟩ := (boundedCode_iff W a).mp ta
    obtain ⟨pb,qb⟩ := (boundedCode_iff W b).mp tb
    simp [h W a b c hp, pa, qa, pb, qb]
  rw [MatchesAt, ← tprovable_iff_provable]
  apply withNumber base x
  apply withNumber base y
  simp [atVar, Bootstrapping.Semiformula.shift_substs, ha, hb]
  refine C_trans (boolean_intro base p hx hy (C_trans and₁ and₂) and₂
    (C_trans and₁ (C_trans and₁ and₂)) (C_trans and₁ (C_trans and₁ (C_trans and₁ and₁))) ?_)
    (and_internal base h _ _ _ _)
  have a := dx.tracks ha (1+1) 1
  have b := dy.tracks hb (1+1) 0
  exact CK_of_C_of_C
    (C_trans (CK_of_C_of_C (C_trans and₁ (C_trans and₁ (C_trans and₁
      (CK_of_C_of_C and₁ (C_trans and₂ and₁))))) (C_trans and₁ and₂)) a)
    (C_trans (CK_of_C_of_C (C_trans and₁ (C_trans and₁ (C_trans and₁
      (CK_of_C_of_C and₁ (C_trans and₂ and₂))))) and₂) b)

theorem produces_or (base : 𝗭 ⊆ T) (x y : V) :
    Produces T x y (x ^⋎ y) (fun _ a b => a ^⋎ b) := by
  simpa only [qqOr, Nat.cast_ofNat] using
    Produces.succ base (Produces.paired base (produces_const T x y 5)
      (produces_pair base x y))

theorem or_internal (base : 𝗭 ⊆ T)
    (h : ∀ (W : World) (a b c : W.N), (W.carrier ⊧/![a.val,b.val,c.val] P) →
      c = a ^⋎ b) (a b c i : V) :
    U ⊢ booleanHyp P (atTwo sat i a ⋎ atTwo sat i b) a b c i 🡒 atTwo sat i c := by
  have ext : 𝗭 ⊢ booleanRule P ((sat ⇜ ![#3,#0]) ⋎ (sat ⇜ ![#3,#1])) := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    let W : World := ⟨M,inferInstance,inferInstance,inferInstance⟩
    simp [booleanRule, dom0, show translation.domain = Omega.domain from rfl, Omega.domain,
      Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq]
    intro u w v t ht hv hw hu hp ta tb hs
    let A' : W.N := ⟨t,(dom_iff _).mpr ht⟩
    let B' : W.N := ⟨v,(dom_iff _).mpr hv⟩
    let Y : W.N := ⟨u,(dom_iff _).mpr hu⟩
    let Z' : W.N := ⟨w,(dom_iff _).mpr hw⟩
    apply (sat_iff W Y Z').mpr
    rw [h W A' B' Z' hp]
    obtain ⟨pa,qa⟩ := (boundedCode_iff W A').mp ta
    obtain ⟨pb,qb⟩ := (boundedCode_iff W B').mp tb
    exact (BoundedSatisfied.or_iff pa qa pb qb).mpr
      (hs.imp (sat_iff W Y A').mp (sat_iff W Y B').mp)
  have d := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base ext)
  simp only [booleanRule, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply,
    LCWQIsoGödelQuote.and, LCWQIsoGödelQuote.or, typed_sub] at d
  simpa [booleanHyp, atOne, atTwo, atThree, Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead, Matrix.vecTail] using TProof.specialize₄! d (fv' a) (fv' b) (fv' c) (fv' i)

theorem matches_or (base : 𝗭 ⊆ T) (hx : Checks T x boundedCode) (hy : Checks T y boundedCode)
    (ha : A.shift = A) (hb : B.shift = B) (dx : MatchesAt T x A) (dy : MatchesAt T y B) :
    Checks T (x ^⋎ y) boundedCode ∧ MatchesAt T (x ^⋎ y) (A ⋎ B) := by
  obtain ⟨P,p,h⟩ := produces_or base x y
  constructor
  · refine checks_node base p hx hy ?_
    intro W a b c hp ta tb
    obtain ⟨pa,qa⟩ := (boundedCode_iff W a).mp ta
    obtain ⟨pb,qb⟩ := (boundedCode_iff W b).mp tb
    simp [h W a b c hp, pa, qa, pb, qb]
  rw [MatchesAt, ← tprovable_iff_provable]
  apply withNumber base x
  apply withNumber base y
  simp [atVar, Bootstrapping.Semiformula.shift_substs, ha, hb]
  refine C_trans (boolean_intro base p hx hy (C_trans and₁ and₂) and₂
    (C_trans and₁ (C_trans and₁ and₂)) (C_trans and₁ (C_trans and₁ (C_trans and₁ and₁))) ?_)
    (or_internal base h _ _ _ _)
  have a := dx.tracks ha (1+1) 1
  have b := dy.tracks hb (1+1) 0
  refine C_trans (CK_of_C_of_C C_id (C_trans and₁ (C_trans and₁ (C_trans and₁ and₂))))
    (or_under ?_ ?_)
  · exact C_trans (CK_of_C_of_C (CK_of_C_of_C
      (C_trans and₁ (C_trans and₁ (C_trans and₁ (C_trans and₁ and₁)))) and₂)
        (C_trans and₁ (C_trans and₁ and₂))) a
  · exact C_trans (CK_of_C_of_C (CK_of_C_of_C
      (C_trans and₁ (C_trans and₁ (C_trans and₁ (C_trans and₁ and₁)))) and₂)
        (C_trans and₁ and₂)) b

end Cardinals.Triples.UniformOmega
end
