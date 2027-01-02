module

public import Cardinals.Triples.UniformOmegaArity
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Bounded

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Cardinals.Triples.Reflection Cardinals.Omega

namespace Cardinals.Triples.UniformOmega
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
open Bootstrapping.Arithmetic

variable {n m w t p q : V}

/-- Translate in the destination context, after simultaneous arithmetic substitution. -/
def under (m w p : V) := direct m (subst ℒₒᵣ w p)

theorem under_typed (hw : IsSemitermVec ℒₒᵣ n m w) (hp : IsSemiformula ℒₒᵣ n p) :
    IsSemiformula ℒₛₑₜ m (under m w p) :=
  direct_typed (hp.subst hw)

theorem under_comp {l v : V} (hp : IsSemiformula ℒₒᵣ l p)
    (hv : IsSemitermVec ℒₒᵣ l n v) (hw : IsSemitermVec ℒₒᵣ n m w) :
    under m w (subst ℒₒᵣ v p) = under m (termSubstVec ℒₒᵣ l w v) p :=
  congrArg (direct m) (substs_substs hp hw hv)

theorem under_rel {k r v : V} (hr : (ℒₒᵣ).IsRel k r)
    (hv : IsSemitermVec ℒₒᵣ k n v) (hw : IsSemitermVec ℒₒᵣ n m w) :
    under m w (^rel k r v) = bindPair
      (premises 2 m (term m (termSubst ℒₒᵣ w v.[0])) (term m (termSubst ℒₒᵣ w v.[1])))
      (if r = 0 then ⌜relation .eq⌝ else ⌜relation .lt⌝) := by
  have hk : k = 2 := (isRel_iff_LOR.mp hr).elim And.left And.left
  subst k
  rw [under, substs_rel hr hv.isUTerm, direct_rel _ hr (hw.termSubstVec hv).isUTerm,
    atomicCode, nth_termSubstVec hv.isUTerm (by simp), nth_termSubstVec hv.isUTerm (by simp)]

theorem under_all (hp : IsSemiformula ℒₒᵣ (n+1) p) (hw : IsSemitermVec ℒₒᵣ n m w) :
    under m w (^∀ p) = qqAll (imp ℒₛₑₜ ⌜dom0⌝ (under (m+1) (qVec ℒₒᵣ w) p)) := by
  rw [under, substs_all hp.isUFormula, direct_all m (hp.subst hw.qVec).isUFormula]
  rfl

theorem under_ex (hp : IsSemiformula ℒₒᵣ (n+1) p) (hw : IsSemitermVec ℒₒᵣ n m w) :
    under m w (^∃ p) = qqExs (qqAnd ⌜dom0⌝ (under (m+1) (qVec ℒₒᵣ w) p)) := by
  rw [under, substs_ex hp.isUFormula, direct_ex m (hp.subst hw.qVec).isUFormula]
  rfl

def boundCode (m w t : V) :=
  atomicCode (m+1) (ltIndex : V) ?[^#0, termBShift ℒₒᵣ (termSubst ℒₒᵣ w t)]

theorem under_ball (ht : IsSemiterm ℒₒᵣ n t) (hp : IsSemiformula ℒₒᵣ (n+1) p)
    (hw : IsSemitermVec ℒₒᵣ n m w) :
    under m w (qqBall (termBShift ℒₒᵣ t) p) =
      qqAll (imp ℒₛₑₜ ⌜dom0⌝ (qqOr (neg ℒₛₑₜ (boundCode m w t))
        (under (m+1) (qVec ℒₒᵣ w) p))) := by
  have h : IsSemiformula ℒₒᵣ (n+1) (^#0 ^≮ termBShift ℒₒᵣ t) := by
    simp [qqNLT, ht.termBShift]
  rw [qqBall, under_all (IsSemiformula.or.mpr ⟨h, hp⟩) hw, under,
    substs_or h.isUFormula hp.isUFormula,
    direct_or _ (h.subst hw.qVec).isUFormula (hp.subst hw.qVec).isUFormula]
  have hv : IsSemitermVec ℒₒᵣ 2 (n+1) ?[^#0, termBShift ℒₒᵣ t] := by simp [ht.termBShift]
  rw [qqNLT, substs_nrel LOR_rel_ltIndex hv.isUTerm,
    direct_nrel _ LOR_rel_ltIndex (hw.qVec.termSubstVec hv).isUTerm,
    termSubstVec_cons₂ (by simp) ht.termBShift.isUTerm, termSubst_bvar, substs_qVec_bShift ht hw]
  simp [under, boundCode, qVec]

theorem under_bex (ht : IsSemiterm ℒₒᵣ n t) (hp : IsSemiformula ℒₒᵣ (n+1) p)
    (hw : IsSemitermVec ℒₒᵣ n m w) :
    under m w (qqBex (termBShift ℒₒᵣ t) p) =
      qqExs (qqAnd ⌜dom0⌝ (qqAnd (boundCode m w t) (under (m+1) (qVec ℒₒᵣ w) p))) := by
  have h : IsSemiformula ℒₒᵣ (n+1) (^#0 ^< termBShift ℒₒᵣ t) := by
    simp [qqLT, ht.termBShift]
  rw [qqBex, under_ex (IsSemiformula.and.mpr ⟨h, hp⟩) hw, under,
    substs_and h.isUFormula hp.isUFormula,
    direct_and _ (h.subst hw.qVec).isUFormula (hp.subst hw.qVec).isUFormula]
  have hv : IsSemitermVec ℒₒᵣ 2 (n+1) ?[^#0, termBShift ℒₒᵣ t] := by simp [ht.termBShift]
  rw [qqLT, substs_rel LOR_rel_ltIndex hv.isUTerm,
    direct_rel _ LOR_rel_ltIndex (hw.qVec.termSubstVec hv).isUTerm,
    termSubstVec_cons₂ (by simp) ht.termBShift.isUTerm, termSubst_bvar, substs_qVec_bShift ht hw]
  simp [under, boundCode, qVec]

theorem direct_neg (hp : IsSemiformula ℒₒᵣ n p) :
    direct n (neg ℒₒᵣ p) = neg ℒₛₑₜ (direct n p) := by
  induction hp using IsSemiformula.induction1 𝚺 with
  | definable => definability
  | rel n k r v hr hv =>
    rw [neg_rel hr hv.isUTerm, direct_nrel _ hr hv.isUTerm, direct_rel _ hr hv.isUTerm]
  | nrel n k r v hr hv =>
    rw [neg_nrel hr hv.isUTerm, direct_rel _ hr hv.isUTerm, direct_nrel _ hr hv.isUTerm,
      (atomic_typed hr hv).isUFormula.neg_neg]
  | verum n => rw [neg_verum, direct_falsum, direct_verum, neg_verum]
  | falsum n => rw [neg_falsum, direct_verum, direct_falsum, neg_falsum]
  | and n p q hp hq ih jh =>
    rw [neg_and hp.isUFormula hq.isUFormula, direct_or _ hp.neg.isUFormula hq.neg.isUFormula,
      direct_and _ hp.isUFormula hq.isUFormula, ih, jh,
      neg_and (direct_typed hp).isUFormula (direct_typed hq).isUFormula]
  | or n p q hp hq ih jh =>
    rw [neg_or hp.isUFormula hq.isUFormula, direct_and _ hp.neg.isUFormula hq.neg.isUFormula,
      direct_or _ hp.isUFormula hq.isUFormula, ih, jh,
      neg_or (direct_typed hp).isUFormula (direct_typed hq).isUFormula]
  | all n p hp ih =>
    have hd := Sentence.quote_isUFormula (V := V) dom0
    have ht := (direct_typed hp).isUFormula
    rw [neg_all hp.isUFormula, direct_ex _ hp.neg.isUFormula, direct_all _ hp.isUFormula,
      ih, imp, neg_all (by simp [hd, ht]), neg_or hd.neg ht, hd.neg_neg]
  | exs n p hp ih =>
    have hd := Sentence.quote_isUFormula (V := V) dom0
    have ht := (direct_typed hp).isUFormula
    rw [neg_ex hp.isUFormula, direct_all _ hp.neg.isUFormula, direct_ex _ hp.isUFormula,
      ih, imp, neg_ex (by simp [hd, ht]), neg_and hd ht]

theorem direct_imp (hp : IsSemiformula ℒₒᵣ n p) (hq : IsSemiformula ℒₒᵣ n q) :
    direct n (imp ℒₒᵣ p q) = imp ℒₛₑₜ (direct n p) (direct n q) := by
  rw [imp, direct_or _ hp.neg.isUFormula hq.isUFormula, direct_neg hp, imp]

theorem under_neg (hp : IsSemiformula ℒₒᵣ n p) (hw : IsSemitermVec ℒₒᵣ n m w) :
    under m w (neg ℒₒᵣ p) = neg ℒₛₑₜ (under m w p) := by
  unfold under
  rw [substs_neg hp hw, direct_neg (hp.subst hw)]

theorem under_and (hp : IsSemiformula ℒₒᵣ n p) (hq : IsSemiformula ℒₒᵣ n q)
    (hw : IsSemitermVec ℒₒᵣ n m w) :
    under m w (p ^⋏ q) = under m w p ^⋏ under m w q := by
  unfold under
  rw [substs_and hp.isUFormula hq.isUFormula,
    direct_and _ (hp.subst hw).isUFormula (hq.subst hw).isUFormula]

theorem under_or (hp : IsSemiformula ℒₒᵣ n p) (hq : IsSemiformula ℒₒᵣ n q)
    (hw : IsSemitermVec ℒₒᵣ n m w) :
    under m w (p ^⋎ q) = under m w p ^⋎ under m w q := by
  unfold under
  rw [substs_or hp.isUFormula hq.isUFormula,
    direct_or _ (hp.subst hw).isUFormula (hq.subst hw).isUFormula]

end Cardinals.Triples.UniformOmega
end
