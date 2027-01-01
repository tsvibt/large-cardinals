module

public import Cardinals.Finite
public import Cardinals.Schemes
public import Foundation.FirstOrder.Arithmetic.Schemata
public import Foundation.FirstOrder.LK.Interpretation
public import Foundation.FirstOrder.SetTheory.Universe

/-! Object-language arithmetic, individual instances and external reflection. -/
@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals

/-- Supply a bounded matrix with slots [witness, input]. The witness may include
a computation trace. Allow the coding to change, with a proof for each input. -/
structure Presentation (P : Problem) where
  matrix : ArithmeticSemisentence 2
  bounded : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 0 matrix
  correct : ∀ n : ℕ, (∃ w : ℕ, ℕ ⊧/![w, n] matrix) ↔ ∃ w, P.check n w

namespace Presentation
variable {P : Problem} (p : Presentation P)

def sentence : ArithmeticSentence := ∀¹ ∃¹ p.matrix

def instanceAt (n : ℕ) : ArithmeticSentence := (∃¹ p.matrix).subst ![↑n]

theorem piTwo : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 2 p.sentence :=
  .pi (.sigma p.bounded)

theorem sigmaOne (n : ℕ) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (p.instanceAt n) :=
  Bounding.Hierarchy.rew (Rew.subst ![(↑n : ClosedTerm ℒₒᵣ)]) (.sigma p.bounded)

theorem models_iff : (ℕ↓[ℒₒᵣ] ⊧ p.sentence) ↔ P.Total := by
  unfold sentence Problem.Total
  simp only [← p.correct]
  simp

theorem models_instance_iff (n : ℕ) :
    (ℕ↓[ℒₒᵣ] ⊧ p.instanceAt n) ↔ ∃ w, P.check n w := by
  rw [← p.correct]
  change ((∃¹ p.matrix).subst ![↑n]).Eval (![] : Fin 0 → ℕ) Empty.elim ↔ _
  rw [Semiformula.eval_substs]
  simp [Matrix.empty_eq]

theorem specialize {T : ArithmeticTheory} (h : T ⊢ p.sentence) (n : ℕ) :
    T ⊢ p.instanceAt n :=
  Entailment.mdp (Theory.Proof.specialize (∃¹ p.matrix) (↑n)) h

/-- This conclusion is in Lean. There is no assertion here that T proves totality. -/
theorem total_of_instances {T : ArithmeticTheory} [T.SoundOnHierarchy 𝚺 1]
    (h : ∀ n, T ⊢ p.instanceAt n) : P.Total :=
  fun n => (p.models_instance_iff n).mp (T.soundOnHierarchy 𝚺 1 (h n) (p.sigmaOne n))

theorem total_of_PA (h : 𝗣𝗔 ⊢ p.sentence) : P.Total :=
  p.total_of_instances (T := 𝗣𝗔) (p.specialize h)

theorem implication {Q : Problem} (q : Presentation Q) (h : 𝗣𝗔 ⊢ p.sentence 🡒 q.sentence) :
    P.Total → Q.Total := by
  have hh := consequence_iff.mp (Theory.Proof.sound h) ℕ inferInstance
  rw [← p.models_iff, ← q.models_iff]
  simpa using hh

end Presentation

/-- External arithmetic Σ₁ soundness along a fixed, syntactically defined translation.
The base B proves its domain and function obligations. Hold the translation fixed as T varies.
Identifying it with the intended arithmetic of T is a separate mathematical task. -/
def ReflectsSigmaOne {L : Language} [L.Eq] {B : Theory L} [𝗘𝗤 L ⪯ B]
    (π : DirectTranslation B ℒₒᵣ) (T : Theory L) : Prop :=
  ∀ σ : ArithmeticSentence, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ → T ⊢ π.translate σ → ℕ↓[ℒₒᵣ] ⊧ σ

namespace ReflectsSigmaOne

variable {L : Language} [L.Eq] {B T U : Theory L} [𝗘𝗤 L ⪯ B]
  {π : DirectTranslation B ℒₒᵣ}

theorem consistent (h : ReflectsSigmaOne π T) : Entailment.Consistent T := by
  apply Entailment.consistent_iff_unprovable_bot.mpr
  intro hb
  have hx := h ⊥ (by simp) (by simpa using hb)
  simp at hx

theorem weaken (h : ReflectsSigmaOne π T) (sub : U ⊆ T) : ReflectsSigmaOne π U :=
  fun σ hσ d => h σ hσ (Entailment.Axiomatized.weakening sub d)

theorem union_iff {S : ℕ → Theory L} (mono : Monotone S) :
    ReflectsSigmaOne π (⋃ n, S n) ↔ ∀ n, ReflectsSigmaOne π (S n) := by
  refine ⟨fun h n => h.weaken (Set.subset_iUnion S n), ?_⟩
  intro h σ hσ d
  obtain ⟨n, dn⟩ := (Schemes.provable_iff mono).mp d
  exact h n σ hσ dn

/-- Enough that the interpreted arithmetic in one model be elementarily equivalent to ℕ.
The model itself need not be well-founded. -/
theorem of_model (M : Type*) [Nonempty M] [Tarski.Structure L M]
    [Tarski.Structure.Eq L M] [M↓[L] ⊧* B] [M↓[L] ⊧* T]
    (standard : π.Model M ≡ₑ[ℒₒᵣ] ℕ) : ReflectsSigmaOne π T := by
  intro σ _ d
  have h := consequence_iff.mp (Theory.Proof.sound d) M inferInstance
  exact standard.models.mp (DirectTranslation.Model.translate_iff.mp h)

theorem total {P : Problem} (h : ReflectsSigmaOne π T) (p : Presentation P)
    (d : ∀ n, T ⊢ π.translate (p.instanceAt n)) : P.Total :=
  fun n => (p.models_instance_iff n).mp (h _ (p.sigmaOne n) (d n))

end ReflectsSigmaOne

/-- One axiom per external index. Index i can stand for order i+1. -/
abbrev zfcScheme (A : ℕ → SetTheorySentence) : SetTheory := 𝗭𝗙𝗖 ∪ Set.range A

theorem reflects_zfcScheme_iff (A : ℕ → SetTheorySentence) {T : SetTheory}
    [𝗘𝗤 ℒₛₑₜ ⪯ T] (π : DirectTranslation T ℒₒᵣ) :
    ReflectsSigmaOne π (zfcScheme A) ↔
      ∀ n, ReflectsSigmaOne π (Schemes.stage 𝗭𝗙𝗖 A n) := by
  rw [zfcScheme, ← Schemes.union_stage, ReflectsSigmaOne.union_iff (Schemes.stage_mono _ _)]

end Cardinals
