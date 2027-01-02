module

public import Cardinals.Triples.UniformWidthLeaves
public import Cardinals.Triples.UniformWidthDef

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

variable {n x y z a b c v e k : V} {C : Bootstrapping.Semiformula V ℒₛₑₜ 0}
variable {P : SetTheorySemisentence 3}

theorem GoodTerm.replace (g : GoodTerm T x) (hx : IsSemiterm ℒₒᵣ n x)
    (s : termShift ℒₒᵣ x = x) (f : Frame T C n v e) (ha : U ⊢ C 🡒 numAt x a) (j : V) :
    U ⊢ C.shift.shift 🡒 atOne dom0 j 🡒
      (atVar (graphAt hx f.vars).shift.shift j 🡘 atVar (valueOperand e a).shift.shift j) := by
  have h := TProof.shift! (TProof.shift! ha)
  simp only [Bootstrapping.Semiformula.shift_imp,shift_numAt] at h
  apply CC_of_CK
  simp only [shift_graphAt hx s,shift_valueOperand]
  simpa [atThree, atVar, valueOperand, Bootstrapping.Semiformula.substs_substs] using
    g.use hx s (f.shift.shift.weaken (B := C.shift.shift ⋏ atOne dom0 j) and₁)
      (C_trans and₁ h) (k := j) and₂

theorem compare_call (base : 𝗭 ⊆ T) (h : Computes P x y z T)
    (gx : GoodTerm T x) (gy : GoodTerm T y) (hx : IsSemiterm ℒₒᵣ n x)
    (hy : IsSemiterm ℒₒᵣ n y) (sx : termShift ℒₒᵣ x = x) (sy : termShift ℒₒᵣ y = y)
    (f : Frame T C n v e) (ha : U ⊢ C 🡒 numAt x a) (hb : U ⊢ C 🡒 numAt y b)
    (hc : U ⊢ C 🡒 numAt z c) (hk : U ⊢ C 🡒 atOne dom0 k)
    {R : Frm 2} {Q : Frm 0}
    (d : U ⊢ ready P a b c e k 🡒 (call (valueOperand e a) (valueOperand e b) R 🡘 Q)) :
    U ⊢ C 🡒 (call (graphAt hx f.vars) (graphAt hy f.vars) R 🡘 Q) := by
  have r : U ⊢ C 🡒 ready P a b c e k :=
    CK_of_C_of_C (CK_of_C_of_C
      (CK_of_C_of_C (C_trans ha (numAt_mem base x a)) (C_trans hb (numAt_mem base y b)))
      (CK_of_C_of_C (C_trans hc (numAt_mem base z c)) (CK_of_C_of_C f.dom hk)))
      (CK_of_C_of_C (h.use ha hb hc)
        (CK_of_C_of_C (C_trans ha ((checks_shifted base hx.isUTerm).1.use a))
          (C_trans hb ((checks_shifted base hy.isUTerm).1.use b))))
  exact chain_under (call_congr (gx.replace hx sx f ha 0) (gy.replace hy sy f hb 1)) (C_trans r d)

theorem combine_at (base : 𝗭 ⊆ T) (h : Computes P x y z T) {o : (ℒₒᵣ).Func 2}
    (d : 𝗭 ⊢ vec_valueRule P o) (gx : GoodTerm T x) (gy : GoodTerm T y)
    (hx : IsSemiterm ℒₒᵣ n x) (hy : IsSemiterm ℒₒᵣ n y)
    (sx : termShift ℒₒᵣ x = x) (sy : termShift ℒₒᵣ y = y)
    (f : Frame T C n v e) (hc : U ⊢ C 🡒 numAt z c) (hk : U ⊢ C 🡒 atOne dom0 k) :
    U ⊢ C 🡒 (call (graphAt hx f.vars) (graphAt hy f.vars) (applyOp (operation o) k) 🡘
      atThree valueAt k e c) := by
  apply withNumber base x
  apply withNumber base y
  have p := TProof.shift! (TProof.shift! (CK_of_C_of_C hc hk))
  simp only [Bootstrapping.Semiformula.shift_and,Bootstrapping.Semiformula.shift_iff,
    Bootstrapping.Semiformula.shift_imp, shift_numAt, shift_one, shift_three,
    shift_call, shift_graphAt hx sx, shift_graphAt hy sy, shift_applyOp] at p ⊢
  exact compare_call base h gx gy hx hy sx sy (f.shift.shift.weaken (C_trans and₁ and₁))
    (a := 0+1) (b := 0) (C_trans and₁ and₂) and₂
    (C_trans (C_trans and₁ and₁) (C_trans p and₁)) (C_trans (C_trans and₁ and₁) (C_trans p and₂))
    (vec_value_internal base d _ _ _ _ _)

theorem binary_good (base : 𝗭 ⊆ T) (gx : GoodTerm T x) (gy : GoodTerm T y)
    (o : (ℒₒᵣ).Func 2) : GoodTerm T (qqFunc (2 : V) ⌜o⌝ ?[x,y]) := by
  apply GoodTerm.make
  intro n v e a k C ht s f ha hk
  obtain ⟨ho,hv⟩ := IsSemiterm.func.mp ht
  rw [termShift_func ho hv.isUTerm,qqFunc_inj] at s
  have sh := (termShiftVec_eq_self_iff_forall hv.isUTerm).mp s.2.2
  have hx := hv.nth (i := 0) (by simp)
  have hy := hv.nth (i := 1) (by simp)
  have sx := sh 0 (by simp)
  have sy := sh 1 (by simp)
  simp only [nth_adjoin_zero,nth_adjoin_one] at hx hy sx sy
  have eq : atVar (graphAt ht f.vars) k =
      call (graphAt hx f.vars) (graphAt hy f.vars) (applyOp (operation o) k) := by
    apply Bootstrapping.Semiformula.ext
    rw [graphAt,hole_at,term_binary n ho hv.isUTerm,binary,nth_adjoin_zero,nth_adjoin_one,nth_adjoin_zero]
    cases o
    · rw [ite_eq_left (by rfl)]
      exact binary_open f.vars (term_typed hx) (term_typed hy) k .add
    · rw [ite_eq_right (by change ((1 : ℕ) : V) ≠ 0; simp)]
      exact binary_open f.vars (term_typed hx) (term_typed hy) k .mul
  rw [eq]
  cases o
  · obtain ⟨P,h,r⟩ := produces_func base x y addIndex
    exact combine_at base h (vec_add_law r).2 gx gy hx hy sx sy f ha hk
  · obtain ⟨P,h,r⟩ := produces_func base x y mulIndex
    exact combine_at base h (vec_mul_law r).2 gx gy hx hy sx sy f ha hk

theorem term_step (base : 𝗭 ⊆ T) (t : V) (ih : ∀ x < t, GoodTerm T x) :
    GoodTerm T t := by
  by_cases h : ∃ n, IsSemiterm ℒₒᵣ n t
  · obtain ⟨n,ht⟩ := h
    rcases IsSemiterm.case_iff.mp ht with ⟨j,_,rfl⟩ | ⟨i,rfl⟩ | ⟨l,o,w,ho,hw,rfl⟩
    · exact variable_good base j
    · apply GoodTerm.make
      intro _ _ _ _ _ _ _ s
      simp at s
    rcases isFunc_iff_LOR.mp ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · obtain rfl := IsSemitermVec.empty_iff.mp hw
      simpa only [qqZero_eq_qqFunc] using! zero_good (V := V) base
    · obtain rfl := IsSemitermVec.empty_iff.mp hw
      simpa only [qqOne_eq_qqFunc] using! one_good (V := V) base
    all_goals
      obtain ⟨u,w,rfl⟩ := eq_doubleton_of_len_eq_two.mp hw.lh
      have l := ih _ (nth_lt_qqFunc_of_lt (i := 0) (by simp))
      have r := ih _ (nth_lt_qqFunc_of_lt (i := 1) (by simp))
      simp only [nth_adjoin_zero,nth_adjoin_one] at l r
    · exact binary_good base l r .add
    · exact binary_good base l r .mul
  · intro n c v e a k g
    exact (h ⟨n,g.1⟩).elim

section
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem all_terms (base : 𝗭 ⊆ T) : ∀ t : M, GoodTerm T t := by
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ 𝚷 (1+1) :=
    models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔)
  exact InductionOnHierarchy.order_induction 𝚷 (1+1) (term_def T) (term_step base)
end

end Cardinals.Triples.UniformWidth
end
