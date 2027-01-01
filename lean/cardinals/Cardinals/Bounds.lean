module

public import Cardinals.Peano

/-! Interfaces for upper bounds and external soundness arguments. -/
@[expose] public section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals
universe u

/-- This assertion is in the metatheory. There is no Gödel coding in its definition. -/
abbrev ArithmeticReflection (T : SetTheory) : Prop := ReflectsSigmaOne Omega.translation T

/-- Provability of the *whole* translated sentence. -/
def Upper {P : Problem} (p : Presentation P) (T : SetTheory) : Prop :=
  T ⊢ Omega.translation.translate p.sentence

namespace Upper
variable {P Q : Problem} {p : Presentation P} {q : Presentation Q} {T : SetTheory}

theorem apply_PA (h : Upper p T) (base : 𝗭𝗙𝗖 ⊆ T) {σ : ArithmeticSentence}
    (d : 𝗣𝗔 ⊢ p.sentence 🡒 σ) : T ⊢ Omega.translation.translate σ := by
  have implication : 𝗭𝗙𝗖 ⊢ Omega.translation.translate p.sentence 🡒
      Omega.translation.translate σ := by simpa using Omega.transfer d
  exact Entailment.mdp (Entailment.Axiomatized.weakening base implication) h

theorem reduce (h : Upper p T) (base : 𝗭𝗙𝗖 ⊆ T)
    (d : 𝗣𝗔 ⊢ p.sentence 🡒 q.sentence) : Upper q T :=
  h.apply_PA base d

theorem total (h : Upper p T) (base : 𝗭𝗙𝗖 ⊆ T) (sound : ArithmeticReflection T) :
    P.Total :=
  sound.total p fun n => h.apply_PA base (Theory.Proof.specialize (∃¹ p.matrix) ↑n)

theorem scheme_iff (p : Presentation P) (A : ℕ → SetTheorySentence) :
    Upper p (zfcScheme A) ↔ ∃ n, Upper p (Schemes.stage 𝗭𝗙𝗖 A n) := by
  rw [zfcScheme, ← Schemes.union_stage]
  exact Schemes.provable_iff (Schemes.stage_mono _ _)

end Upper

/-- A different model may witness each finite stage. All models in this
definition satisfy full ZFC. Only the additional axiom list is truncated. -/
def HasStandardModel (T : SetTheory) : Prop :=
  ∃ (V : Type u) (_ : SetStructure V) (_ : Nonempty V) (_ : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖),
    (V↓[ℒₛₑₜ] ⊧* T) ∧ Omega.Standard V

theorem HasStandardModel.reflects {T : SetTheory} (h : HasStandardModel T) :
    ArithmeticReflection T := by
  obtain ⟨V, m, ne, zfc, ht, std⟩ := h
  exact Omega.reflects std T

theorem reflect_of_stage_models (A : ℕ → SetTheorySentence)
    (models : ∀ n, HasStandardModel.{u} (Schemes.stage 𝗭𝗙𝗖 A n)) :
    ArithmeticReflection (zfcScheme A) :=
  (reflects_zfcScheme_iff A _).mpr (fun n => (models n).reflects)

end Cardinals
