module

public import Cardinals.Triples.UniformOmegaComparison
public import Cardinals.Triples.UniformOmegaReduction

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Cardinals.Triples.Reflection Cardinals.Omega
namespace Cardinals.Triples.UniformOmega
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {T : SetTheory} [T.Presentation 𝚺 1]

open Entailment
local notation "U" => Theory.internalize V T
local notation "Frm" => Bootstrapping.Semiformula V ℒₛₑₜ
local notation "bv'" => Bootstrapping.Semiterm.bvar
local notation "fv'" => Bootstrapping.Semiterm.fvar

def qfTest : Reflection.Predicate := .mkSigma “p. !(binderPlan.result ℒₒᵣ) 0 0 p”

theorem qfTest_iff (p : V) : Holds qfTest p ↔ binders p = 0 := by
  simp only [Holds, qfTest, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
  simpa [binders, eq_comm] using
    (binderTest.result_defined (L := ℒₒᵣ)).defined ![0,0,p]

/-- The open proof is obtained independently of direct provability. -/
def qfMatrix (T : SetTheory) [T.Presentation 𝚺 1] (g a : ℕ) : ArithmeticSentence :=
  “∀ b, !(isSemisentence ℒₒᵣ).sigma 1 b → !qfTest b →
    ∃ y, !bridgeGraph y ↑g ↑a b ∧ !(provable T) y”

theorem qfMatrix_iff (g a : ℕ) :
    (V↓[ℒₒᵣ] ⊧ qfMatrix T g a) ↔
      ∀ b : V, (ℒₒᵣ).IsSemisentence 1 b → Holds qfTest b → Provable T (bridgeCode (g : V) a b) := by
  simp [qfMatrix, models_iff, Holds]

theorem qf_matrix (base : 𝗭 ⊆ T) : 𝗜𝚺₁ ⊢ qfMatrix T (Encodable.encode dom0) assertionIndex := by
  apply Arithmetic.complete.{0}
  intro M _ _
  rw [qfMatrix_iff]
  intro b hb h
  have d := matrix_imp_qf base hb ((qfTest_iff b).mp h)
  rw [matrixImp, Sentence.quote_eq_encode, Sentence.quote_eq_encode] at d
  exact d

def qfForward (T : SetTheory) [T.Presentation 𝚺 1] : ArithmeticSentence :=
  “∀ b, !(isSemisentence ℒₒᵣ).sigma 1 b → !qfTest b →
    ∀ x, !qqExsDef x b → !(directTest T) x → !(proofTest T) x”

theorem qf_forward (base : 𝗭 ⊆ T) : 𝗜𝚺₁ ⊢ qfForward T := by
  apply Arithmetic.complete.{0}
  intro M _ _
  simp [qfForward]
  intro b hb h d
  exact (matrix_imp_at base hb d).mpr (matrix_imp_qf base hb ((qfTest_iff b).mp h))

def residual (T : SetTheory) [T.Presentation 𝚺 1] (g a : ℕ) : ArithmeticSentence :=
  “∀ b, !(isSemisentence ℒₒᵣ).sigma 1 b → !isBounded.sigma b → ¬ !qfTest b →
    ∀ x, !qqExsDef x b → !(directTest T) x →
      ∃ y, !bridgeGraph y ↑g ↑a b ∧ !(provable T) y”

theorem residual_iff (g a : ℕ) :
    (V↓[ℒₒᵣ] ⊧ residual T g a) ↔
      ∀ b : V, (ℒₒᵣ).IsSemisentence 1 b → IsBounded b → binders b ≠ 0 →
        Holds (directTest T) (qqExs b) → Provable T (bridgeCode (g : V) a b) := by
  simp only [Ne, ← qfTest_iff]
  simp [residual, models_iff, Holds]

theorem forward_residual (base : 𝗭 ⊆ T) : 𝗣𝗔 ⊢ forwardComparison T 🡘 residual T (Encodable.encode dom0) assertionIndex := by
  apply Arithmetic.complete.{0}
  intro M _ _
  suffices (M↓[ℒₒᵣ] ⊧ forwardComparison T) ↔ (M↓[ℒₒᵣ] ⊧ residual T (Encodable.encode dom0) assertionIndex) by
    simpa only [models_iff, LogicalConnective.HomClass.map_iff, LogicalConnective.Prop.iff_eq] using this
  rw [forwardComparison_iff, residual_iff]
  have eq (b : M) : bridgeCode (↑(Encodable.encode dom0) : M) assertionIndex b =
      matrixImp ⌜assertion⌝ b := by
    rw [matrixImp, Sentence.quote_eq_encode, Sentence.quote_eq_encode]
    rfl
  simp only [eq]
  constructor
  · exact fun h b hb hbd _ hd => (matrix_imp_at base hb hd).mp (h b hb hbd hd)
  · intro h b hb hbd hd
    apply (matrix_imp_at base hb hd).mpr
    by_cases e : binders b = 0
    · exact matrix_imp_qf base hb e
    · exact h b hb hbd e hd

end Cardinals.Triples.UniformOmega
end
