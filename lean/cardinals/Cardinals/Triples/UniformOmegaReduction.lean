module

public import Cardinals.Triples.UniformOmegaOpen

/-! Reduction of the forward comparison over all internally coded matrices. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Cardinals.Triples.Reflection Cardinals.Omega
namespace Cardinals.Triples.UniformOmega
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {T : SetTheory} [T.Presentation 𝚺 1]

def bridgeGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y g a b. ∃ p q r x u v, !directGraph p 1 b ∧ !qqAndDef q g p ∧
    !(freeGraph ℒₛₑₜ) r q ∧ !qqExsDef x b ∧ !openGraph u a x ∧
    !(shiftGraph ℒₛₑₜ) v u ∧ !(impGraph ℒₛₑₜ) y r v”

def bridgeCode (g a b : V) :=
  imp ℒₛₑₜ (free ℒₛₑₜ (qqAnd g (direct 1 b)))
    (shift ℒₛₑₜ (openCode a (qqExs b)))

instance bridge_defined : 𝚺ᴬ₁-Function₃ (bridgeCode : V → V → V → V) via bridgeGraph :=
  .mk fun v => by
    simp only [bridgeGraph, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
    simp [bridgeCode]

def forwardComparison (T : SetTheory) [T.Presentation 𝚺 1] : ArithmeticSentence :=
  ∀¹ ((premise syntaxTests (directTest T)).val 🡒 (proofTest T).val)

def matrixComparison (T : SetTheory) [T.Presentation 𝚺 1] (g a : ℕ) : ArithmeticSentence :=
  “∀ b, !(isSemisentence ℒₒᵣ).sigma 1 b → !isBounded.sigma b →
    ∀ x, !qqExsDef x b → !(directTest T) x →
      ∃ y, !bridgeGraph y ↑g ↑a b ∧ !(provable T) y”

theorem matrixComparison_iff (g a : ℕ) :
    (V↓[ℒₒᵣ] ⊧ matrixComparison T g a) ↔
      ∀ b : V, (ℒₒᵣ).IsSemisentence 1 b → IsBounded b → Holds (directTest T) (qqExs b) →
        Provable T (bridgeCode (g : V) a b) := by
  simp [matrixComparison, models_iff, Holds]

theorem forwardComparison_iff :
    (V↓[ℒₒᵣ] ⊧ forwardComparison T) ↔
      ∀ b : V, (ℒₒᵣ).IsSemisentence 1 b → IsBounded b → Holds (directTest T) (qqExs b) →
        Holds (proofTest T) (qqExs b) := by
  have h : (V↓[ℒₒᵣ] ⊧ forwardComparison T) ↔ ∀ x : V, (ℒₒᵣ).IsSentence x →
      IsPrenexHierarchy 𝚺 1 x → Holds (directTest T) x → Holds (proofTest T) x := by
    simp only [← closed_iff, ← prenex_iff]
    simp [forwardComparison, premise, models_iff, Holds]
  rw [h]
  constructor
  · intro d b hb hbd
    exact d _ (Language.IsSemisentence.exs_iff.mpr (by simpa using hb))
      (isPrenexHierarchy_iff_exists_qqToPrenex.mpr ⟨b, rfl, hbd⟩)
  · intro d x hc hp
    obtain ⟨b, rfl, hbd⟩ := isPrenexHierarchy_iff_exists_qqToPrenex.mp hp
    exact d b (by simpa using Language.IsSemisentence.exs_iff.mp hc) hbd

theorem forward_reduction (base : 𝗭 ⊆ T) :
    𝗣𝗔 ⊢ forwardComparison T 🡘
      matrixComparison T (Encodable.encode dom0) assertionIndex := by
  apply Arithmetic.complete.{0}
  intro M _ _
  suffices (M↓[ℒₒᵣ] ⊧ forwardComparison T) ↔
      (M↓[ℒₒᵣ] ⊧ matrixComparison T (Encodable.encode dom0) assertionIndex) by
    simpa only [models_iff, LogicalConnective.HomClass.map_iff, LogicalConnective.Prop.iff_eq] using this
  rw [forwardComparison_iff, matrixComparison_iff]
  apply forall_congr'
  intro b
  apply forall_congr'
  intro hb
  apply forall_congr'
  intro _
  apply forall_congr'
  intro hd
  have e := matrix_imp_at base hb hd
  rw [matrixImp, Sentence.quote_eq_encode, Sentence.quote_eq_encode] at e
  exact e

theorem diagonal_forward :
    𝗣𝗔 ⊢ forwardComparison Iteration.theory 🡘
      matrixComparison Iteration.theory (Encodable.encode dom0) assertionIndex :=
  forward_reduction (Set.Subset.trans z_subset_zfc Set.subset_union_left)

end Cardinals.Triples.UniformOmega
end
