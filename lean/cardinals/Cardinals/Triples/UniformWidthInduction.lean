module

public import Cardinals.Triples.UniformWidthBind
public import Cardinals.Triples.UniformWidthAtoms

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

variable {p : V}

theorem good_all (base : 𝗭 ⊆ T) (g : Good T p) : Good T (qqAll p) := by
  apply Good.make
  intro n v e a C hp hb f ha hd
  have h := Language.IsSemisentence.all_iff.mp hp
  have b : IsBounded p := by
    obtain ⟨u,r,_,hr,rfl⟩ := hb.of_all
    simp [hr, qqNLT]
  have eq : body hp f.vars = ∀¹ ((⌜dom0⌝ : Frm 1) 🡒 child h f.vars) := by
    apply Bootstrapping.Semiformula.ext
    have d := direct_typed h.isSemiformula
    have t : IsSemiformula ℒₛₑₜ (n+1) (⌜dom0⌝ : V) :=
      ⟨Sentence.quote_isUFormula dom0,(Sentence.quote_isSemiformul₁ dom0).bv_le.trans (by simp)⟩
    change subst ℒₛₑₜ v (direct n _) = _
    rw [direct_all n h.isSemiformula.isUFormula,
      substs_all (IsSemiformula.imp.mpr ⟨t,d⟩).isUFormula,
      imp,substs_or t.isUFormula.neg d.isUFormula, substs_neg t f.typed.qVec,
      shrink_one (Sentence.quote_isSemiformul₁ dom0) f.typed.qVec (by simp),
      f.vars.q,nth_adjoin_zero,subst_eq_self (Sentence.quote_isSemiformul₁ dom0) (by simp) (by simp)]
    rw [← f.vars.q]
    rfl
  rw [eq] at hd
  obtain ⟨P,d,r⟩ := produces_all base p p
  apply withNumber base p
  have z := TProof.shift! (CK_of_C_of_C ha hd)
  simp only [Bootstrapping.Semiformula.shift_imp, Bootstrapping.Semiformula.shift_and,
    Bootstrapping.Semiformula.shift_all,shift_two,shift_numAt,shift_child,closed_shift] at z ⊢
  have ff := f.shift.weaken (B := C.shift ⋏ numAt p 0) and₁
  have l := lift_all base g h b ff (a := 0) and₂ (C_trans and₁ (C_trans z and₂))
  exact C_trans (extend_intro base d (checks_bounded base hb hp.isSemiformula.isUFormula)
    and₂ (C_trans and₁ (C_trans z and₁)) ff.dom l) (vec_extend_all base r _ _ _)

theorem good_ex (base : 𝗭 ⊆ T) (g : Good T p) : Good T (qqExs p) := by
  apply Good.make
  intro n v e a C hp hb f ha hd
  have h := Language.IsSemisentence.exs_iff.mp hp
  have b : IsBounded p := by
    obtain ⟨u,r,_,hr,rfl⟩ := hb.of_ex
    simp [hr, qqLT]
  have eq : body hp f.vars = ∃¹ ((⌜dom0⌝ : Frm 1) ⋏ child h f.vars) := by
    apply Bootstrapping.Semiformula.ext
    have d := direct_typed h.isSemiformula
    have t : IsSemiformula ℒₛₑₜ (n+1) (⌜dom0⌝ : V) :=
      ⟨Sentence.quote_isUFormula dom0,(Sentence.quote_isSemiformul₁ dom0).bv_le.trans (by simp)⟩
    change subst ℒₛₑₜ v (direct n _) = _
    rw [direct_ex n h.isSemiformula.isUFormula,
      substs_ex (IsSemiformula.and.mpr ⟨t,d⟩).isUFormula,
      substs_and t.isUFormula d.isUFormula,
      shrink_one (Sentence.quote_isSemiformul₁ dom0) f.typed.qVec (by simp),
      f.vars.q,nth_adjoin_zero,subst_eq_self (Sentence.quote_isSemiformul₁ dom0) (by simp) (by simp)]
    rw [← f.vars.q]
    rfl
  rw [eq] at hd
  obtain ⟨P,d,r⟩ := produces_ex base p p
  apply withNumber base p
  have z := TProof.shift! (CK_of_C_of_C ha hd)
  simp only [Bootstrapping.Semiformula.shift_imp, Bootstrapping.Semiformula.shift_and,
    Bootstrapping.Semiformula.shift_exs,shift_two,shift_numAt,shift_child,closed_shift] at z ⊢
  have ff := f.shift.weaken (B := C.shift ⋏ numAt p 0) and₁
  have l := lift_ex base g h b ff (a := 0) and₂ (C_trans and₁ (C_trans z and₂))
  exact C_trans (extend_intro base d (checks_bounded base hb hp.isSemiformula.isUFormula)
    and₂ (C_trans and₁ (C_trans z and₁)) ff.dom l) (vec_extend_ex base r _ _ _)

theorem formula_step (base : 𝗭 ⊆ T) (terms : ∀ t : V, GoodTerm T t)
    (p : V) (ih : ∀ q < p, Good T q) : Good T p := by
  by_cases h : ∃ n, IsSemiformula ℒₒᵣ n p
  · obtain ⟨n,hp⟩ := h
    rcases IsSemiformula.case_iff.mp hp with
      ⟨k,r,v,hr,hv,rfl⟩ | ⟨k,r,v,hr,hv,rfl⟩ | rfl | rfl |
      ⟨u,w,_,_,rfl⟩ | ⟨u,w,_,_,rfl⟩ | ⟨q,_,rfl⟩ | ⟨q,_,rfl⟩
    · have hk := (isRel_iff_LOR.mp hr).elim And.left And.left
      subst k
      obtain ⟨x,y,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
      rcases isRel_iff_LOR.mp hr with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact good_rel base (terms x) (terms y) .eq
      · exact good_rel base (terms x) (terms y) .lt
    · have hk := (isRel_iff_LOR.mp hr).elim And.left And.left
      subst k
      obtain ⟨x,y,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
      rcases isRel_iff_LOR.mp hr with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact good_nrel base (terms x) (terms y) .eq
      · exact good_nrel base (terms x) (terms y) .lt
    · exact good_top base
    · exact good_bot T
    · exact good_and base (ih u (by simp)) (ih w (by simp))
    · exact good_or base (ih u (by simp)) (ih w (by simp))
    · exact good_all base (ih q (by simp))
    · exact good_ex base (ih q (by simp))
  · intro n c v e a g
    exact (h ⟨n,g.1.isSemiformula⟩).elim

section
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem all_formulas (base : 𝗭 ⊆ T) : ∀ p : M, Good T p := by
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ 𝚷 (1+1) :=
    models_of_subtheory (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔)
  exact InductionOnHierarchy.order_induction 𝚷 (1+1) (formula_def T)
    (formula_step base (all_terms base))
end

end Cardinals.Triples.UniformWidth
end
