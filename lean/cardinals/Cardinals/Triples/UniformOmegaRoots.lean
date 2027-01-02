module

public import Cardinals.Triples.UniformOmegaExtend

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

open Bootstrapping.Arithmetic

def secondBody {p : V} (hp : (ℒₒᵣ).IsSemisentence (1+1) p) : Frm 2 :=
  ⟨direct (1+1) p, by simpa [one_add_one_eq_two] using direct_typed hp.isSemiformula⟩

def TwoSlots (T : SetTheory) [T.Presentation 𝚺 1] {p : V}
    (hp : (ℒₒᵣ).IsSemisentence (1+1) p) :=
  ∀ k i a : V, Theory.internalize V T ⊢
    ((atOne dom0 k ⋏ atOne dom0 i) ⋏
      ((secondBody hp).subst ![fv' k, fv' i] ⋏ numAt p a)) 🡒 atThree sat2 k i a

variable {p : V} {hp : (ℒₒᵣ).IsSemisentence (1+1) p}

theorem second_shift (hp : (ℒₒᵣ).IsSemisentence (1+1) p) :
    (secondBody hp).shift = secondBody hp :=
  Bootstrapping.Semiformula.ext (direct_closed hp).shift_eq

theorem TwoSlots.all (h : TwoSlots T hp) (i a : V) :
    U ⊢ ((atOne dom0 i ⋏ (∀¹ ((⌜dom0⌝ : Frm 1) 🡒 operand (secondBody hp) i))) ⋏
      numAt p a) 🡒 ∀¹ ((⌜dom0⌝ : Frm 1) 🡒 nextSat i a) := by
  apply Nonempty.map (fun d => TProof.generalizeAux d)
  have d : U ⊢ (∀¹ ((⌜dom0⌝ : Frm 1) 🡒 operand (secondBody hp) (i+1))) 🡒
      ((⌜dom0⌝ : Frm 1) 🡒 operand (secondBody hp) (i+1)).subst ![fv' 0] :=
    Nonempty.map (fun s => TProof.specializeWithCtxAux s (fv' 0))
      (show U ⊢ (∀¹ ((⌜dom0⌝ : Frm 1) 🡒 operand (secondBody hp) (i+1))) 🡒
        ∀¹ ((⌜dom0⌝ : Frm 1) 🡒 operand (secondBody hp) (i+1)) from C_id)
  change U ⊢ _ 🡒 _
  simp only [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_and,
    Bootstrapping.Semiformula.shift_all, Bootstrapping.Semiformula.shift_imp, shift_one,
    shift_numAt, shift_operand, closed_shift, second_shift]
  simp [Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiformula.substs_substs,
    nextSat, closed_shift]
  apply CC_of_CK
  refine C_trans (CK_of_C_of_C (CK_of_C_of_C and₂ (C_trans and₁ (C_trans and₁ and₁)))
    (CK_of_C_of_C ?_ (C_trans and₁ and₂))) (h 0 (i+1) (a+1))
  simp [operand, Bootstrapping.Semiformula.substs_substs] at d
  exact C_trans (CK_of_C_of_C (C_trans (C_trans and₁ (C_trans and₁ and₂)) d) and₂)
    (CK_of_CC C_id)

theorem TwoSlots.ex (h : TwoSlots T hp) (i a : V) :
    U ⊢ ((atOne dom0 i ⋏ (∃¹ ((⌜dom0⌝ : Frm 1) ⋏ operand (secondBody hp) i))) ⋏
      numAt p a) 🡒 ∃¹ ((⌜dom0⌝ : Frm 1) ⋏ nextSat i a) := by
  apply CK_of_CC
  apply CK_of_CC
  apply C_swap
  apply eliminate
  simp only [Bootstrapping.Semiformula.shift_imp, Bootstrapping.Semiformula.shift_exs,
    shift_one, shift_numAt]
  apply CC_of_CK
  apply CC_of_CK
  refine C_trans ?_ (introduce _ (fv' 0))
  simp [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs,
    Bootstrapping.Semiformula.substs_substs, operand, nextSat, closed_shift, second_shift]
  exact CK_of_C_of_C (C_trans and₁ (C_trans and₁ and₁))
    (C_trans (CK_of_C_of_C (CK_of_C_of_C (C_trans and₁ (C_trans and₁ and₁))
      (C_trans and₁ and₂)) (CK_of_C_of_C (C_trans and₁ (C_trans and₁ and₂)) and₂))
      (h 0 (i+1) (a+1)))

theorem extend_intro (base : 𝗭 ⊆ T) {z a c i : V} {P : SetTheorySemisentence 3}
    (d : Computes P p p z T) (hz : Checks T z boundedCode) {C Q : Frm 0}
    (ha : U ⊢ C 🡒 numAt p a) (hc : U ⊢ C 🡒 numAt z c)
    (hi : U ⊢ C 🡒 atOne dom0 i) (hq : U ⊢ C 🡒 Q) :
    U ⊢ C 🡒 extendHyp P Q a c i :=
  CK_of_C_of_C (CK_of_C_of_C (C_trans ha (numAt_mem base p a))
    (CK_of_C_of_C (C_trans hc (numAt_mem base z c)) hi))
    (CK_of_C_of_C (CK_of_C_of_C (d.use ha ha hc) (C_trans hc (hz.use c))) hq)

theorem matches_all (base : 𝗭 ⊆ T) (h : TwoSlots T hp)
    (hz : IsBounded (qqAll p)) (hb : (ℒₒᵣ).IsSemisentence 1 (qqAll p)) :
    MatchesAt T (qqAll p) (matrixBody hb) := by
  have e : atVar (matrixBody hb) 0 =
      ∀¹ ((⌜dom0⌝ : Frm 1) 🡒 operand (secondBody hp) 0) := by
    have eq : matrixBody hb =
        ∀¹ (((⌜dom0⌝ : Frm 1).subst ![bv' 0]) 🡒 secondBody hp) := by
      apply Bootstrapping.Semiformula.ext
      simp only [matrixBody, secondBody, direct_all 1 hp.isSemiformula.isUFormula,
        Bootstrapping.Semiformula.val_all, Bootstrapping.Semiformula.val_imp]
      change _ = qqAll (imp ℒₛₑₜ (subst ℒₛₑₜ ?[^#0] ⌜dom0⌝) _)
      rw [subst_eq_self (Sentence.quote_isSemiformul₁ (V := V) dom0) (by simp) (by simp)]
    simp [eq, atVar, SemitermVec.q, Bootstrapping.Semiformula.substs_substs, operand]
  obtain ⟨P,d,r⟩ := produces_all base p p
  rw [MatchesAt, ← tprovable_iff_provable, e]
  apply withNumber base p
  simp only [Bootstrapping.Semiformula.shift_and, Bootstrapping.Semiformula.shift_all,
    Bootstrapping.Semiformula.shift_imp, closed_shift, shift_one, shift_two, shift_operand,
    second_shift, shift_numAt, zero_add]
  exact C_trans (extend_intro base d (checks_bounded base hz hb.isSemiformula.isUFormula)
    and₂ (C_trans and₁ and₂) (C_trans and₁ (C_trans and₁ and₁))
    (C_trans (CK_of_C_of_C (C_trans and₁ and₁) and₂) (h.all 1 0)))
    (extend_all base r 0 (1+1) 1)

theorem matches_ex (base : 𝗭 ⊆ T) (h : TwoSlots T hp)
    (hz : IsBounded (qqExs p)) (hb : (ℒₒᵣ).IsSemisentence 1 (qqExs p)) :
    MatchesAt T (qqExs p) (matrixBody hb) := by
  have e : atVar (matrixBody hb) 0 =
      ∃¹ ((⌜dom0⌝ : Frm 1) ⋏ operand (secondBody hp) 0) := by
    have eq : matrixBody hb =
        ∃¹ (((⌜dom0⌝ : Frm 1).subst ![bv' 0]) ⋏ secondBody hp) := by
      apply Bootstrapping.Semiformula.ext
      simp only [matrixBody, secondBody, direct_ex 1 hp.isSemiformula.isUFormula,
        Bootstrapping.Semiformula.val_exs, Bootstrapping.Semiformula.val_and]
      change _ = qqExs (qqAnd (subst ℒₛₑₜ ?[^#0] ⌜dom0⌝) _)
      rw [subst_eq_self (Sentence.quote_isSemiformul₁ (V := V) dom0) (by simp) (by simp)]
    simp [eq, atVar, SemitermVec.q, Bootstrapping.Semiformula.substs_substs, operand]
  obtain ⟨P,d,r⟩ := produces_ex base p p
  rw [MatchesAt, ← tprovable_iff_provable, e]
  apply withNumber base p
  simp only [Bootstrapping.Semiformula.shift_and, Bootstrapping.Semiformula.shift_exs,
    closed_shift, shift_one, shift_two, shift_operand,
    second_shift, shift_numAt, zero_add]
  exact C_trans (extend_intro base d (checks_bounded base hz hb.isSemiformula.isUFormula)
    and₂ (C_trans and₁ and₂) (C_trans and₁ (C_trans and₁ and₁))
    (C_trans (CK_of_C_of_C (C_trans and₁ and₁) and₂) (h.ex 1 0)))
    (extend_ex base r 0 (1+1) 1)

def widthTwo (T : SetTheory) [T.Presentation 𝚺 1] (V : Type*) [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :=
  ∀ p : V, IsBounded p → ∀ hp : (ℒₒᵣ).IsSemisentence (1+1) p, TwoSlots T hp

theorem roots_of_two (base : 𝗭 ⊆ T) (d : widthTwo T V) :
    RootCase T (qqAll : V → V) ∧ RootCase T (qqExs : V → V) := by
  constructor
  · intro q h hb
    have hq : IsBounded q := by
      obtain ⟨u,r,_,hr,rfl⟩ := h.of_all
      simp [hr, qqNLT]
    exact matches_all base (d q hq (Language.IsSemisentence.all_iff.mp hb)) h hb
  · intro q h hb
    have hq : IsBounded q := by
      obtain ⟨u,r,_,hr,rfl⟩ := h.of_ex
      simp [hr, qqLT]
    exact matches_ex base (d q hq (Language.IsSemisentence.exs_iff.mp hb)) h hb

theorem matrix_imp_of_two (base : 𝗭 ⊆ T) (d : widthTwo T V)
    {b : V} (hb : (ℒₒᵣ).IsSemisentence 1 b) (hd : IsBounded b) :
    Provable T (matrixImp ⌜assertion⌝ b) :=
  matrix_imp_of_roots base (roots_of_two base d).1 (roots_of_two base d).2 hb hd

theorem forward_of_two (base : 𝗭 ⊆ T)
    (d : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔], widthTwo T M) :
    𝗣𝗔 ⊢ forwardComparison T :=
  forward_of_roots base fun M _ _ => roots_of_two base (d M)

end Cardinals.Triples.UniformOmega
end
