module

public import Cardinals.Omega

/-! Correctness of the translation on ω-standard models and the route from
such a model to external arithmetic reflection for a theory of sets. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Omega

section Numerals

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- No assumption of external well-foundedness beyond the standardness of ω. -/
def Standard (V : Type*) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] : Prop :=
  ∀ x ∈ (ω : V), ∃ n : ℕ, (n : V) = x

theorem cast_mem {a b : ℕ} (h : a < b) : (a : V) ∈ (b : V) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [num_succ_def, mem_succ_iff]
    exact (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h)).imp (congrArg Nat.cast) ih

theorem cast_injective : Function.Injective (Nat.cast : ℕ → V) := by
  intro a b eq
  rcases lt_trichotomy a b with h | h | h
  · exact (ne_of_mem (cast_mem h) eq).elim
  · exact h
  · exact (ne_of_mem (cast_mem h) eq.symm).elim

theorem cast_mem_iff (a b : ℕ) : (a : V) ∈ (b : V) ↔ a < b := by
  refine ⟨fun h => ?_, cast_mem⟩
  rcases lt_trichotomy a b with hl | rfl | hg
  · exact hl
  · exact (mem_irrefl _ h).elim
  · exact (mem_asymm h (cast_mem hg)).elim

theorem cast_plus (a b : ℕ) : ((a+b : ℕ) : V) = plus (a : V) (b : V) := by
  induction a with
  | zero => rw [Nat.zero_add, cast_zero_def, plus_zero]
  | succ a ih => rw [Nat.succ_add, num_succ_def, num_succ_def, plus_succ (ofNat_mem_ω a), ih]

theorem cast_times (a b : ℕ) : ((a*b : ℕ) : V) = times (a : V) (b : V) := by
  induction a with
  | zero => rw [Nat.zero_mul, cast_zero_def, times_zero]
  | succ a ih => rw [Nat.succ_mul, cast_plus, num_succ_def, times_succ (ofNat_mem_ω a), ih]

end Numerals

section Model

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

theorem dom_iff (x : V) : translation.Dom x ↔ x ∈ (ω : V) := by
  rw [DirectTranslation.dom_iff]
  simp [translation, domain, Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq]

def identify (h : Standard V) : ℕ ≃ translation.Model V :=
  Equiv.ofBijective (fun n : ℕ => ⟨↑n, (dom_iff _).mpr (ofNat_mem_ω n)⟩) <| by
    constructor
    · intro a b e
      exact cast_injective (V := V) (congrArg DirectTranslation.Model.val e)
    · intro x
      obtain ⟨n, hn⟩ := h _ ((dom_iff _).mp x.dom)
      exact ⟨n, DirectTranslation.Model.val_inj_iff.mp hn⟩

theorem identify_val (h : Standard V) (n : ℕ) : (identify h n).val = (n : V) := rfl

theorem elementary (h : Standard V) : ℕ ≡ₑ[ℒₒᵣ] translation.Model V := by
  apply Tarski.Structure.ElementaryEquiv.of_equiv (identify h)
  · intro k R v w hv
    rw [← funext hv, DirectTranslation.Model.rel_iff]
    cases R
    · change v 0 = v 1 ↔ _
      simp [translation, rel, Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq]
      exact (identify h).injective.eq_iff.symm
    · change v 0 < v 1 ↔ _
      simp [translation, rel, Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq]
      exact (cast_mem_iff (V := V) _ _).symm
  · intro k f v w hv
    rw [← funext hv, DirectTranslation.Model.func_iff]
    cases f
    · change (graph .zero).val ((↑(0 : ℕ) : V) :> fun i => (↑(v i) : V))
      simp [graph, Semiformula.Operator.val, zero_def]
    · change (graph .one).val ((↑(1 : ℕ) : V) :> fun i => (↑(v i) : V))
      simp [graph, Semiformula.Operator.val, one_def', succ]
    · change (graph .add).val ((↑(v 0 + v 1) : V) :> fun i => (↑(v i) : V))
      simp [graph, Semiformula.Operator.val, cast_plus]
    · change (graph .mul).val ((↑(v 0 * v 1) : V) :> fun i => (↑(v i) : V))
      simp [graph, Semiformula.Operator.val, cast_times]

theorem translate_iff (h : Standard V) (σ : ArithmeticSentence) :
    (V↓[ℒₛₑₜ] ⊧ translation.translate σ) ↔ ℕ↓[ℒₒᵣ] ⊧ σ :=
  DirectTranslation.Model.translate_iff.trans (elementary h).models.symm

theorem reflects (h : Standard V) (T : SetTheory) [V↓[ℒₛₑₜ] ⊧* T] :
    ReflectsSigmaOne translation T :=
  ReflectsSigmaOne.of_model V (elementary h).symm

end Model

/-- A well-founded membership model cannot have nonstandard naturals.
Induction inside the model is used only for the definable predecessor property. -/
theorem standard_of_wellFounded {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
    (wf : WellFounded (α := V) (· ∈ ·)) : Standard V := by
  have pred : ∀ x ∈ (ω : V), x = ∅ ∨ ∃ y ∈ (ω : V), x = succ y := by
    apply naturalNumber_induction
    · definability
    · exact .inl rfl
    · exact fun y hy _ => .inr ⟨y, hy, rfl⟩
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro hx
    rcases pred x hx with rfl | ⟨y, hy, rfl⟩
    · exact ⟨0, rfl⟩
    · obtain ⟨n, rfl⟩ := ih y (mem_succ_self y) hy
      exact ⟨n + 1, rfl⟩

theorem zfc_reflects : ReflectsSigmaOne translation 𝗭𝗙𝗖 :=
  reflects (standard_of_wellFounded Universe.wellFounded.{0}) 𝗭𝗙𝗖

/-- A derivation in ZFC of the translated Π₂ assertion gives actual witnesses. -/
theorem total_of_zfc {P : Problem} (p : Presentation P)
    (d : 𝗭𝗙𝗖 ⊢ translation.translate p.sentence) : P.Total := by
  have h := standard_of_wellFounded Universe.wellFounded.{0}
  exact p.models_iff.mp ((translate_iff h _).mp (models_of_provable inferInstance d))

end Cardinals.Omega
end
