module

public import Cardinals.Triples.UniformOmegaArity
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.FreeVariables

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Cardinals.Triples.Reflection Cardinals.Omega

namespace Cardinals.Triples.UniformOmega
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem fixed {m : ℕ} (φ : SetTheorySemisentence m) {n : V}
    (h : (m : V) ≤ n) : (ℒₛₑₜ).IsSemisentence n (⌜φ⌝ : V) :=
  .of_shift_eq ⟨Sentence.quote_isUFormula φ, (Sentence.quote_isSemiformula φ).bv_le.trans h⟩
    (Semisentence.shift_quote φ)

theorem argument_closed {d i : ℕ} {n a : V} (hi : (i : V) < n + ↑d)
    (ha : (ℒₛₑₜ).IsSemisentence (n+1) a) :
    (ℒₛₑₜ).IsSemisentence (n + ↑d) (argument d i n a) := by
  have hw := slots_typed (L := ℒₛₑₜ) d hi
  apply Language.IsSemisentence.of_shift_eq (argument_typed hi ha.isSemiformula)
  unfold argument
  rw [shift_substs ha.isSemiformula hw, ha.shift_eq]
  suffices termShiftVec ℒₛₑₜ (n + 1) (slots d (i : V) n) = slots d (i : V) n by rw [this]
  apply (termShiftVec_eq_self_iff_forall hw.isUTerm).mpr
  intro j hj
  rcases zero_or_succ j with rfl | ⟨j, rfl⟩
  · simp [slots]
  · simp only [slots, nth_adjoin_succ, nth_offset d n j (by simpa using hj), termShift_bvar]

private theorem closedPair {d : ℕ} {n m a b c : V}
    (e : n + ↑d = m+1+1) (ha : (ℒₛₑₜ).IsSemisentence (n+1) a)
    (hb : (ℒₛₑₜ).IsSemisentence (n+1) b) (hc : (ℒₛₑₜ).IsSemisentence (n + ↑d) c) :
    (ℒₛₑₜ).IsSemisentence m (bindPair (premises d n a b) c) := by
  have h : (2 : V) ≤ n + ↑d := by rw [e, ← one_add_one_eq_two]; simp
  have h1 : (1 : V) < n + ↑d := lt_of_lt_of_le (by simp) h
  have h0 : (0 : V) < n + ↑d := lt_trans (by simp) h1
  simp only [bindPair, imp, premises, Language.IsSemisentence.all_iff, ← e,
    Language.IsSemisentence.or_iff, Language.IsSemisentence.neg_iff,
    Language.IsSemisentence.and_iff]
  exact ⟨⟨⟨fixed dom0 (by simpa using h1.le), argument_closed (by simpa using h0) ha⟩,
    ⟨⟨fixed dom1 (by simpa using h), argument_closed (by simpa using h1) hb⟩,
      .verum _⟩⟩, hc⟩

theorem term_closed {n t : V} (ht : IsSemiterm ℒₒᵣ n t) :
    termShift ℒₒᵣ t = t → (ℒₛₑₜ).IsSemisentence (n+1) (term n t) := by
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => definability
  | bvar z hz =>
    intro _
    apply Language.IsSemisentence.of_shift_eq (term_typed (IsSemiterm.bvar.mpr hz))
    have he : (ℒₛₑₜ).IsRel (2 : V) 0 := by
      simpa using (isRel_quote_quote (V := V) (L := ℒₛₑₜ) (k := 2) (x := 0)).mpr ⟨.eq, rfl⟩
    rw [term_bvar, outputEq, shift_rel he (by simp)]
    simp
  | fvar x => simp
  | func k f v hf hv ih =>
    intro h
    rw [termShift_func hf hv.isUTerm, qqFunc_inj] at h
    have sh := (termShiftVec_eq_self_iff_forall hv.isUTerm).mp h.2.2
    rcases Bootstrapping.Arithmetic.isFunc_iff_LOR.mp hf with h | h | h | h
    all_goals obtain ⟨rfl, _⟩ := h
    · rw [term_nullary n hf hv.isUTerm]
      split <;> exact fixed _ (by simp)
    · rw [term_nullary n hf hv.isUTerm]
      split <;> exact fixed _ (by simp)
    all_goals
      rw [term_binary n hf hv.isUTerm]
      apply closedPair _ (ih 0 (by simp) (sh 0 (by simp))) (ih 1 (by simp) (sh 1 (by simp)))
      · split <;> exact fixed _ (by simp)
      · simp [← add_assoc, ← one_add_one_eq_two, ← two_add_one_eq_three]

private theorem atomic_closed {n k r v : V} (hr : (ℒₒᵣ).IsRel k r)
    (hv : IsSemitermVec ℒₒᵣ k n v) (h : termShiftVec ℒₒᵣ k v = v) :
    (ℒₛₑₜ).IsSemisentence n (atomicCode n r v) := by
  have hk : k = 2 := (Bootstrapping.Arithmetic.isRel_iff_LOR.mp hr).elim And.left And.left
  subst k
  have sh := (termShiftVec_eq_self_iff_forall hv.isUTerm).mp h
  apply closedPair _ (term_closed (hv.nth (by simp)) (sh 0 (by simp)))
    (term_closed (hv.nth (by simp)) (sh 1 (by simp)))
  · split <;> exact fixed _ (by simp)
  · simp [← add_assoc, ← one_add_one_eq_two]

theorem direct_closed {n p : V} (hp : (ℒₒᵣ).IsSemisentence n p) :
    (ℒₛₑₜ).IsSemisentence n (direct n p) := by
  have ht := hp.isSemiformula
  revert hp
  induction ht using IsSemiformula.induction1 𝚺 with
  | definable => definability
  | rel n k r v hr hv =>
    intro h
    have e := h.shift_eq
    rw [shift_rel hr hv.isUTerm, qqRel_inj] at e
    rw [direct_rel n hr hv.isUTerm]
    exact atomic_closed hr hv e.2.2
  | nrel n k r v hr hv =>
    intro h
    have e := h.shift_eq
    rw [shift_nrel hr hv.isUTerm, qqNRel_inj] at e
    rw [direct_nrel n hr hv.isUTerm, Language.IsSemisentence.neg_iff]
    exact atomic_closed hr hv e.2.2
  | verum n => simp [direct_verum]
  | falsum n => simp [direct_falsum]
  | and n p q hp hq ih jh =>
    rw [direct_and n hp.isUFormula hq.isUFormula, Language.IsSemisentence.and_iff,
      Language.IsSemisentence.and_iff]
    exact fun h => ⟨ih h.1, jh h.2⟩
  | or n p q hp hq ih jh =>
    rw [direct_or n hp.isUFormula hq.isUFormula, Language.IsSemisentence.or_iff,
      Language.IsSemisentence.or_iff]
    exact fun h => ⟨ih h.1, jh h.2⟩
  | all n p hp ih =>
    rw [direct_all n hp.isUFormula, Language.IsSemisentence.all_iff,
      Language.IsSemisentence.all_iff, imp, Language.IsSemisentence.or_iff,
      Language.IsSemisentence.neg_iff]
    exact fun h => ⟨fixed dom0 (by simp), ih h⟩
  | exs n p hp ih =>
    rw [direct_ex n hp.isUFormula, Language.IsSemisentence.exs_iff,
      Language.IsSemisentence.exs_iff, Language.IsSemisentence.and_iff]
    exact fun h => ⟨fixed dom0 (by simp), ih h⟩

end Cardinals.Triples.UniformOmega
end
