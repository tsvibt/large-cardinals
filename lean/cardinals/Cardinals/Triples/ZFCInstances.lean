module

public import Cardinals.Triples.AxiomTests

/-!
# Splitting an internal ZFC axiom

A proof in a nonstandard PA model can contain nonstandard matrices in the
two axiom schemes. For every other ZFC axiom, the actual standard sentence
can be recovered. No soundness of the model or of ZFC is used.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Cardinals.Triples.Reflection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem singleton_iff (σ : SetTheorySentence) (p : V) :
    p ∈ ({σ} : SetTheory).axiomClass ↔ p = ⌜σ⌝ := by
  change V ⊧/![p] (Bounding.Prenex.ofΔ₀ ⟨“x. x = ↑(Encodable.encode σ)”,
    (Bounding.Hierarchy.zero_iff_bounded (Γ := 𝚺)).mp (by simp)⟩ 𝚺 1).val ↔ _
  simp [Bounding.Prenex.models_ofΔ₀,
    Sentence.quote_eq_encode, -Bounding.Prenex.val_sigmaInv]

theorem list_iff (l : List SetTheorySentence) (p : V) :
    let := Theory.Presentation.ofList l
    p ∈ Theory.axiomClass {σ | σ ∈ l} ↔ ∃ σ ∈ l, p = ⌜σ⌝ := by
  induction l with
  | nil =>
    change p ∈ (∅ : SetTheory).axiomClass ↔ _
    simp
  | cons σ l ih =>
    let := Theory.Presentation.ofList l
    change p ∈ Theory.axiomClass (({σ} : SetTheory) ∪ {φ | φ ∈ l}) ↔ _
    rw [Theory.mem_axiomClass_union, singleton_iff]
    refine (Iff.or Iff.rfl ih).trans ?_
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

theorem finite_iff (T : SetTheory) (h : Set.Finite T) (p : V) :
    let := Theory.Presentation.ofFinite T h
    p ∈ T.axiomClass ↔ ∃ σ ∈ T, p = ⌜σ⌝ := by
  exact (list_iff h.toFinset.toList p).trans (by simp)

theorem zfc_iff (p : V) : p ∈ (𝗭𝗙𝗖).axiomClass ↔
    (∃ σ ∈ 𝗕𝗦𝗧, p = ⌜σ⌝) ∨ p = ⌜Axiom.choice⌝ ∨
    (∃ t, IsSemiformula ℒₛₑₜ 1 t ∧ IsClosure ℒₛₑₜ p (sepCode t)) ∨
    (∃ t, IsSemiformula ℒₛₑₜ 2 t ∧ IsClosure ℒₛₑₜ p (replCode t)) := by
  have ac : p ∈ (𝗔𝗖).axiomClass ↔ p = ⌜Axiom.choice⌝ := singleton_iff _ _
  have basicEq : p ∈ (𝗕𝗦𝗧).axiomClass ↔ ∃ σ ∈ 𝗕𝗦𝗧, p = ⌜σ⌝ := finite_iff _ basic_finite _
  rw [base_iff, basicEq, ac, sepTest_iff, replTest_iff]
  have reorder (a b c d : Prop) : ((a ∨ b) ∨ c) ∨ d ↔ a ∨ d ∨ b ∨ c := by tauto
  exact reorder _ _ _ _

end Cardinals.Triples.Reflection
end
