module

public import Cardinals.Triples.SetSyntax

/-!
# Recognizing universally closed axiom instances

Open a closed matrix by replacing the bound variables by their numbered free
counterparts. Two matrices giving the same open formula have identical codes:
rebind both in a common larger context. Taking the actual bound-variable
supremum fixes the number of quantifiers, even for formulas omitting parameters.
This is the reverse test used for the separation and replacement schemata.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Cardinals.Triples.Reflection

variable {L : Language} [L.Encodable] [L.LORDefinable]

private def opened {m : ℕ} (β : Semiproposition L m) : Proposition L :=
  β ⇜ fun i : Fin m => (&↑i : SyntacticTerm L)

private theorem reopen {m k : ℕ} (β : Semiproposition L m) (h : m ≤ k)
    (hf : β.freeVariables = ∅) :
    (⌜(Rew.fixitr 0 k ▹ opened β : Semiproposition L (0+k))⌝ : ℕ) = ⌜β⌝ := by
  have he : (Rew.fixitr 0 k ▹ opened β : Semiproposition L (0+k)) =
      Rew.castLE (by omega : m ≤ 0+k) ▹ β := by
    unfold opened Rewriting.subst
    rw [← TransitiveRewriting.comp_app]
    apply Semiformula.rew_eq_of_funEqOn
    · intro i
      simp [Rew.comp_app, Rew.fixitr_fvar, Fin.ext_iff, lt_of_lt_of_le i.isLt h]
    · intro x hx
      simp [Semiformula.FVar?, hf] at hx
  rw [he, Semiformula.quote_castLE]

private theorem unique_body {m : ℕ} (β : Semiproposition L m)
    (hf : β.freeVariables = ∅) (φ : Proposition L) (he : opened β = φ) :
    (⌜β⌝ : ℕ) = ⌜(Rew.fixitr 0 φ.fvSup ▹ φ : Semiproposition L (0+φ.fvSup))⌝ := by
  let γ : Semiproposition L (0+φ.fvSup) := Rew.fixitr 0 φ.fvSup ▹ φ
  have hg : γ.freeVariables = ∅ :=
    Finset.eq_empty_of_forall_notMem fun x hx => not_fvar?_fixitr φ x hx
  have hop : opened γ = φ := Semiformula.subst_comp_fixitr φ
  have h₁ := reopen β (Nat.le_add_right m (0 + φ.fvSup)) hf
  have h₂ := reopen γ (Nat.le_add_left _ m) hg
  rw [he] at h₁
  rw [hop] at h₂
  exact h₁.symm.trans h₂

private theorem open_code {m : ℕ} (β : Semiproposition L m) :
    subst L (fvarVec (m : ℕ)) (⌜β⌝ : ℕ) = ⌜opened β⌝ := by
  let w : SemitermVec ℕ L m 0 := fun i => ⌜(&↑i : SyntacticTerm L)⌝
  have hw : fvarVec m = w.val := by
    apply nth_ext (by simp)
    intro i hi
    rw [len_fvarVec] at hi
    have e := SemitermVec.val_nth_eq w ⟨i, hi⟩
    rw [nth_fvarVec _ _ hi]
    simpa [w] using e.symm
  rw [hw]
  change ((⌜β⌝ : Bootstrapping.Semiformula ℕ L m).subst w).val =
    (⌜opened β⌝ : Bootstrapping.Semiformula ℕ L 0).val
  rw [opened, Semiformula.typed_quote_substs]

def IsClosure (L : Language) [L.Encodable] [L.LORDefinable]
    {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (p q : V) : Prop :=
  ∃ b, L.IsSemisentence (bv L b) b ∧ p = qqAlls b (bv L b) ∧ subst L (fvarVec (bv L b)) b = q

def closureGraph (L : Language) [L.Encodable] [L.LORDefinable] : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma “p q. ∃ b m, !(bvGraph L) m b ∧ !(isSemisentence L).sigma m b ∧
    !qqAllsDef p b m ∧ ∃ v, !fvarVecDef v m ∧ !(substsGraph L) q v b”

instance closure_defined {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    𝚺ᴬ₁-Relation[V] IsClosure L via closureGraph L :=
  .mk fun v => by simp [closureGraph, IsClosure, eq_comm]

theorem closure_iff (p : ℕ) (φ : Proposition L) :
    IsClosure L p (⌜φ⌝ : ℕ) ↔ p = ⌜φ.univCl⌝ := by
  rw [Sentence.quote_def, Semiformula.coe_univCl_eq_univCl', quote_univCl']
  let γ : Semiproposition L (0+φ.fvSup) := Rew.fixitr 0 φ.fvSup ▹ φ
  have hγ : bv L (⌜γ⌝ : ℕ) = 0+φ.fvSup := (bv_quote_fixitr φ).trans (Nat.zero_add _).symm
  constructor
  · rintro ⟨b, hb, rfl, hs⟩
    let m := bv L b
    obtain ⟨σ, eq⟩ := Language.IsSemisentence.sound (n := m) hb
    let β : Semiproposition L m := Rewriting.emb σ
    have eb : (⌜β⌝ : ℕ) = b := eq
    have es : opened β = φ := (Semiformula.quote_inj_iff (V := ℕ)).mp (by
      rw [← open_code, eb]
      exact hs)
    have e : b = (⌜γ⌝ : ℕ) := eb.symm.trans (unique_body β (by simp [β]) φ es)
    rw [e, hγ, natCast_nat]
  · intro hp
    refine ⟨⌜γ⌝, ?_⟩
    rw [hγ, open_code, opened, Semiformula.subst_comp_fixitr]
    exact ⟨.of_shift_eq (by simpa using Semiformula.quote_isSemiformula (V := ℕ) γ)
      (quote_shift_fixitr φ), by simpa using hp, rfl⟩

end Cardinals.Triples.Reflection
end
