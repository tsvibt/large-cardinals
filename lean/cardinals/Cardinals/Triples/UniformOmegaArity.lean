module

public import Cardinals.Triples.UniformOmegaCode

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Cardinals.Triples.Reflection Cardinals.Omega

namespace Cardinals.Triples.UniformOmega
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem liftQuote {m : ℕ} (φ : SetTheorySemisentence m) {n : V}
    (h : (m : V) ≤ n) : IsSemiformula ℒₛₑₜ n (⌜φ⌝ : V) :=
  ⟨Sentence.quote_isUFormula φ, (Sentence.quote_isSemiformula φ).bv_le.trans h⟩

private theorem output_typed {n x : V} (hx : IsSemiterm ℒₛₑₜ (n+1) x) :
    IsSemiformula ℒₛₑₜ (n+1) (outputEq x) := by
  have he : (ℒₛₑₜ).IsRel (2 : V) 0 := by
    simpa using (isRel_quote_quote (V := V) (L := ℒₛₑₜ) (k := 2) (x := 0)).mpr ⟨.eq, rfl⟩
  exact IsSemiformula.rel.mpr ⟨he, by simp [hx]⟩

theorem argument_typed {d i : ℕ} {n a : V}
    (hi : (i : V) < n + ↑d) (ha : IsSemiformula ℒₛₑₜ (n+1) a) :
    IsSemiformula ℒₛₑₜ (n + ↑d) (argument d i n a) :=
  ha.subst (slots_typed d hi)

theorem premises_typed (d : ℕ) {n a b : V} (h : 2 ≤ n + ↑d)
    (ha : IsSemiformula ℒₛₑₜ (n+1) a) (hb : IsSemiformula ℒₛₑₜ (n+1) b) :
    IsSemiformula ℒₛₑₜ (n + ↑d) (premises d n a b) := by
  have h1 : (1 : V) < n + ↑d := lt_of_lt_of_le (by simp) h
  have h0 : (0 : V) < n + ↑d := lt_trans (by simp) h1
  exact IsSemiformula.and.mpr
    ⟨IsSemiformula.and.mpr ⟨liftQuote dom0 (by simpa using h1.le),
      argument_typed (by simpa using h0) ha⟩,
     IsSemiformula.and.mpr ⟨IsSemiformula.and.mpr ⟨liftQuote dom1 (by simpa using h),
      argument_typed (by simpa using h1) hb⟩, IsSemiformula.verum⟩⟩

theorem bindPair_typed {m p q : V} (hp : IsSemiformula ℒₛₑₜ (m+1+1) p)
    (hq : IsSemiformula ℒₛₑₜ (m+1+1) q) : IsSemiformula ℒₛₑₜ m (bindPair p q) :=
  IsSemiformula.all.mpr (IsSemiformula.all.mpr (IsSemiformula.imp.mpr ⟨hp, hq⟩))

private theorem width (n : V) (d : ℕ) : n + ↑(d+1) = n + ↑d + 1 := by
  rw [Nat.cast_succ, add_assoc]

theorem binary_typed {n a b : V} (f : V) (ha : IsSemiformula ℒₛₑₜ (n+1) a)
    (hb : IsSemiformula ℒₛₑₜ (n+1) b) :
    IsSemiformula ℒₛₑₜ (n+1) (binary n f a b) := by
  have e : n + ↑(3 : ℕ) = n+1+1+1 := by rw [width n 2, width n 1, Nat.cast_one]
  have h : (2 : V) ≤ n + ↑(3 : ℕ) := by rw [e, ← one_add_one_eq_two]; simp
  apply bindPair_typed
  · rw [← e]
    exact premises_typed 3 h ha hb
  · rw [← e]
    split <;> exact liftQuote _ (by simp)

theorem term_typed {n t : V} (ht : IsSemiterm ℒₒᵣ n t) :
    IsSemiformula ℒₛₑₜ (n+1) (term n t) := by
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => definability
  | bvar z hz =>
    rw [term_bvar]
    exact output_typed (by simp [hz])
  | fvar x =>
    rw [term_fvar]
    exact output_typed (by simp)
  | func k f v hf hv ih =>
    rcases Bootstrapping.Arithmetic.isFunc_iff_LOR.mp hf with h | h | h | h
    all_goals obtain ⟨rfl, _⟩ := h
    · rw [term_nullary n hf hv.isUTerm]
      split <;> exact liftQuote _ (by simp)
    · rw [term_nullary n hf hv.isUTerm]
      split <;> exact liftQuote _ (by simp)
    all_goals
      rw [term_binary n hf hv.isUTerm]
      exact binary_typed _ (ih 0 (by simp)) (ih 1 (by simp))

theorem atomic_typed {n k r v : V} (hr : (ℒₒᵣ).IsRel k r)
    (hv : IsSemitermVec ℒₒᵣ k n v) : IsSemiformula ℒₛₑₜ n (atomicCode n r v) := by
  have hk : k = 2 := (Bootstrapping.Arithmetic.isRel_iff_LOR.mp hr).elim And.left And.left
  subst k
  have e : n + ↑(2 : ℕ) = n+1+1 := by rw [width n 1, Nat.cast_one]
  apply bindPair_typed
  · rw [← e]
    exact premises_typed 2 (by simp) (term_typed (hv.nth (by simp))) (term_typed (hv.nth (by simp)))
  · rw [← e]
    split <;> exact liftQuote _ (by simp)

theorem direct_typed {n p : V} (hp : IsSemiformula ℒₒᵣ n p) :
    IsSemiformula ℒₛₑₜ n (direct n p) := by
  induction hp using IsSemiformula.induction1 𝚺 with
  | definable => definability
  | rel n k r v hr hv => rw [direct_rel n hr hv.isUTerm]; exact atomic_typed hr hv
  | nrel n k r v hr hv => rw [direct_nrel n hr hv.isUTerm]; exact (atomic_typed hr hv).neg
  | verum n => rw [direct_verum]; simp
  | falsum n => rw [direct_falsum]; simp
  | and n p q hp hq ih jh =>
    rw [direct_and n hp.isUFormula hq.isUFormula]
    exact IsSemiformula.and.mpr ⟨ih, jh⟩
  | or n p q hp hq ih jh =>
    rw [direct_or n hp.isUFormula hq.isUFormula]
    exact IsSemiformula.or.mpr ⟨ih, jh⟩
  | all n p hp ih =>
    rw [direct_all n hp.isUFormula]
    exact IsSemiformula.all.mpr (IsSemiformula.imp.mpr ⟨liftQuote dom0 (by simp), ih⟩)
  | exs n p hp ih =>
    rw [direct_ex n hp.isUFormula]
    exact IsSemiformula.exs.mpr (IsSemiformula.and.mpr ⟨liftQuote dom0 (by simp), ih⟩)

end Cardinals.Triples.UniformOmega
end
