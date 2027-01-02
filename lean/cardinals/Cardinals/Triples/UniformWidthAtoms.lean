module

public import Cardinals.Triples.UniformWidthTerms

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

variable {n x y z a v e : V} {C : Bootstrapping.Semiformula V ℒₛₑₜ 0}
variable {P : SetTheorySemisentence 3} {r : (ℒₒᵣ).Rel 2}

theorem atom_at (base : 𝗭 ⊆ T) (h : Computes P x y z T)
    (d : 𝗭 ⊢ vec_atomRule P r) (gx : GoodTerm T x) (gy : GoodTerm T y)
    (hx : IsSemiterm ℒₒᵣ n x) (hy : IsSemiterm ℒₒᵣ n y)
    (sx : termShift ℒₒᵣ x = x) (sy : termShift ℒₒᵣ y = y) (f : Frame T C n v e)
    (ha : U ⊢ C 🡒 numAt z a)
    (hd : U ⊢ C 🡒 call (graphAt hx f.vars) (graphAt hy f.vars) ⌜relation r⌝) :
    U ⊢ C 🡒 atTwo truthAt e a := by
  apply withNumber base x
  apply withNumber base y
  have p := TProof.shift! (TProof.shift! (CK_of_C_of_C ha hd))
  simp only [Bootstrapping.Semiformula.shift_and, Bootstrapping.Semiformula.shift_imp,
    shift_numAt, shift_two,
    shift_call, shift_graphAt hx sx, shift_graphAt hy sy, closed_shift] at p ⊢
  let B := (C.shift.shift ⋏ numAt x (0+1)) ⋏ numAt y 0
  have hf : Frame T B n (up n (up n v)) (e+1+1) := f.shift.shift.weaken (C_trans and₁ and₁)
  have g := compare_call base h gx gy hx hy sx sy hf (a := 0+1) (b := 0)
    (C_trans and₁ and₂) and₂ (C_trans (C_trans and₁ and₁) (C_trans p and₁)) hf.dom
    (vec_atom_internal base d _ _ _ _)
  exact C_trans (CK_of_C_of_C (C_trans g and₁)
    (C_trans (C_trans and₁ and₁) (C_trans p and₂))) (CK_of_CC C_id)

theorem good_rel (base : 𝗭 ⊆ T) (gx : GoodTerm T x) (gy : GoodTerm T y)
    (s : (ℒₒᵣ).Rel 2) : Good T (qqRel (2 : V) ⌜s⌝ ?[x,y]) := by
  apply Good.make
  intro n v e a C hp _ f ha hd
  obtain ⟨hr,hv⟩ := IsSemiformula.rel.mp hp.isSemiformula
  have eq := hp.shift_eq
  rw [shift_rel hr hv.isUTerm,qqRel_inj] at eq
  have sh := (termShiftVec_eq_self_iff_forall hv.isUTerm).mp eq.2.2
  have hx := hv.nth (i := 0) (by simp)
  have hy := hv.nth (i := 1) (by simp)
  have sx := sh 0 (by simp)
  have sy := sh 1 (by simp)
  simp only [nth_adjoin_zero,nth_adjoin_one] at hx hy sx sy
  have g : body hp f.vars = call (graphAt hx f.vars) (graphAt hy f.vars) ⌜relation s⌝ := by
    apply Bootstrapping.Semiformula.ext
    change subst ℒₛₑₜ v (direct n _) = _
    rw [direct_rel n hr hv.isUTerm,atomicCode,nth_adjoin_zero,nth_adjoin_one,nth_adjoin_zero]
    cases s
    · rw [ite_eq_left (by rfl)]
      exact relation_open f.vars (term_typed hx) (term_typed hy) .eq
    · rw [ite_eq_right (by change ((1 : ℕ) : V) ≠ 0; simp)]
      exact relation_open f.vars (term_typed hx) (term_typed hy) .lt
  rw [g] at hd
  cases s
  · obtain ⟨P,h,t⟩ := produces_rel base x y eqIndex
    exact atom_at base h (vec_eq_law t) gx gy hx hy sx sy f ha hd
  · obtain ⟨P,h,t⟩ := produces_rel base x y ltIndex
    exact atom_at base h (vec_lt_law t) gx gy hx hy sx sy f ha hd

theorem dual_at (base : 𝗭 ⊆ T) (h : Computes P x y z T)
    (d : 𝗭 ⊢ vec_dualRule P r) (gx : GoodTerm T x) (gy : GoodTerm T y)
    (hx : IsSemiterm ℒₒᵣ n x) (hy : IsSemiterm ℒₒᵣ n y)
    (sx : termShift ℒₒᵣ x = x) (sy : termShift ℒₒᵣ y = y) (f : Frame T C n v e)
    (ha : U ⊢ C 🡒 numAt z a)
    (hd : U ⊢ C 🡒 ∼call (graphAt hx f.vars) (graphAt hy f.vars) ⌜relation r⌝) :
    U ⊢ C 🡒 atTwo truthAt e a := by
  apply withNumber base x
  apply withNumber base y
  have p := TProof.shift! (TProof.shift! (CK_of_C_of_C ha hd))
  simp only [Bootstrapping.Semiformula.shift_and, Bootstrapping.Semiformula.shift_imp,
    Bootstrapping.Semiformula.shift_neg, shift_numAt, shift_two,
    shift_call, shift_graphAt hx sx, shift_graphAt hy sy, closed_shift] at p ⊢
  let B := (C.shift.shift ⋏ numAt x (0+1)) ⋏ numAt y 0
  have hf : Frame T B n (up n (up n v)) (e+1+1) := f.shift.shift.weaken (C_trans and₁ and₁)
  have g := compare_call base h gx gy hx hy sx sy hf (a := 0+1) (b := 0)
    (C_trans and₁ and₂) and₂ (C_trans (C_trans and₁ and₁) (C_trans p and₁)) hf.dom
    (vec_dual_internal base d _ _ _ _)
  exact C_trans (CK_of_C_of_C (C_trans (C_trans g and₂) CCNCN')
    (C_trans (C_trans and₁ and₁) (C_trans p and₂))) (CK_of_CC C_id)

theorem good_nrel (base : 𝗭 ⊆ T) (gx : GoodTerm T x) (gy : GoodTerm T y)
    (s : (ℒₒᵣ).Rel 2) : Good T (qqNRel (2 : V) ⌜s⌝ ?[x,y]) := by
  apply Good.make
  intro n v e a C hp _ f ha hd
  obtain ⟨hr,hv⟩ := IsSemiformula.nrel.mp hp.isSemiformula
  have eq := hp.shift_eq
  rw [shift_nrel hr hv.isUTerm,qqNRel_inj] at eq
  have sh := (termShiftVec_eq_self_iff_forall hv.isUTerm).mp eq.2.2
  have hx := hv.nth (i := 0) (by simp)
  have hy := hv.nth (i := 1) (by simp)
  have sx := sh 0 (by simp)
  have sy := sh 1 (by simp)
  simp only [nth_adjoin_zero,nth_adjoin_one] at hx hy sx sy
  have g : body hp f.vars = ∼call (graphAt hx f.vars) (graphAt hy f.vars) ⌜relation s⌝ := by
    apply Bootstrapping.Semiformula.ext
    change subst ℒₛₑₜ v (direct n _) = _
    rw [direct_nrel n hr hv.isUTerm,substs_neg (atomic_typed hr hv) f.typed,
      Bootstrapping.Semiformula.val_neg,atomicCode,nth_adjoin_zero,nth_adjoin_one,nth_adjoin_zero]
    cases s
    · rw [ite_eq_left (by rfl),relation_open f.vars (term_typed hx) (term_typed hy) .eq]
      rfl
    · rw [ite_eq_right (by change ((1 : ℕ) : V) ≠ 0; simp),
        relation_open f.vars (term_typed hx) (term_typed hy) .lt]
      rfl
  rw [g] at hd
  cases s
  · obtain ⟨P,h,t⟩ := produces_nrel base x y eqIndex
    exact dual_at base h (vec_ne_law t) gx gy hx hy sx sy f ha hd
  · obtain ⟨P,h,t⟩ := produces_nrel base x y ltIndex
    exact dual_at base h (vec_nlt_law t) gx gy hx hy sx sy f ha hd

end Cardinals.Triples.UniformWidth
end
