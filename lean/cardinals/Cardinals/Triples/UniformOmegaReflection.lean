module

public import Cardinals.Triples.UniformOmegaClosed
public import Cardinals.Triples.UniformOmegaQuote
public import Cardinals.Triples.LocalReflection

/-! Actual proofs of the direct translation. The matrix presentation below
is uniform in the input. Comparison with partial truth is still local. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Cardinals.Triples.Reflection Cardinals.Omega

namespace Cardinals.Triples.UniformOmega
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable (T : SetTheory) [T.Presentation 𝚺 1]

def directTest : Reflection.Predicate := .mkSigma
  “x. ∃ p, !directGraph p 0 x ∧ !(provable T) p”

theorem directTest_iff (x : V) :
    Holds (directTest T) x ↔ Provable T (direct 0 x) := by
  simp only [Holds, directTest, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
  simp

def matrixAux (g : ℕ) : Reflection.Predicate := .mkSigma
  “x. ∃ b p a y d, !qqExsDef x b ∧ !(isSemisentence ℒₒᵣ).sigma 1 b ∧
    !isBounded.sigma b ∧ !directGraph p 1 b ∧
    !qqAndDef a ↑g p ∧ !qqExsDef y a ∧ !(proof T).sigma d y”

private theorem matrix_aux (g : ℕ) (x : V) :
    Holds (matrixAux T g) x ↔ ∃ b, x = qqExs b ∧ (ℒₒᵣ).IsSemisentence 1 b ∧
      IsBounded b ∧ Provable T (qqExs (qqAnd (g : V) (direct 1 b))) := by
  simp only [Holds, matrixAux, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
  simp [Provable]

def matrixTest := matrixAux T (Encodable.encode dom0)

theorem matrixTest_iff (x : V) :
    Holds (matrixTest T) x ↔ ∃ b, x = qqExs b ∧ (ℒₒᵣ).IsSemisentence 1 b ∧
      IsBounded b ∧ Provable T (qqExs (qqAnd ⌜dom0⌝ (direct 1 b))) := by
  rw [Sentence.quote_eq_encode]
  exact matrix_aux T _ _

theorem guarded_iff (x : V) :
    Holds (premise syntaxTests (directTest T)) x ↔ Holds (matrixTest T) x := by
  have e : Holds (premise syntaxTests (directTest T)) x ↔
      Holds syntaxTests.isSentence x ∧ Holds syntaxTests.isPrenex x ∧ Holds (directTest T) x := by
    simp [Holds, premise]
  rw [e, closed_iff, prenex_iff, isPrenexHierarchy_iff_exists_qqToPrenex,
      directTest_iff, matrixTest_iff]
  simp only [qqToPrenex_succ, qqToPrenex_zero, qqQuant_sigma]
  constructor
  · rintro ⟨hc, ⟨b, rfl, hb⟩, hd⟩
    have h := Language.IsSemisentence.exs_iff.mp hc
    rw [direct_ex _ h.isSemiformula.isUFormula, zero_add] at hd
    exact ⟨b, rfl, by simpa using h, hb, hd⟩
  · rintro ⟨b, rfl, hc, hb, hd⟩
    rw [direct_ex _ hc.isSemiformula.isUFormula, zero_add]
    exact ⟨Language.IsSemisentence.exs_iff.mpr (by simpa using hc), ⟨b, rfl, hb⟩, hd⟩

theorem guarded_matrix :
    𝗜𝚺₁ ⊢ ∀¹ ((premise syntaxTests (directTest T)).val 🡘 (matrixTest T).val) := by
  apply Arithmetic.complete.{0}
  intro M _ _
  simpa [models_iff, Holds, Matrix.constant_eq_singleton] using guarded_iff (V := M) T

theorem compiler_total :
    𝗜𝚺₁ ⊢ (“∀ n p, !(isSemisentence ℒₒᵣ).sigma n p →
      ∃ q, !directGraph q n p ∧ !(isSemisentence ℒₛₑₜ).sigma n q” : ArithmeticSentence) := by
  apply Arithmetic.complete.{0}
  intro M _ _
  simp only [models_iff]
  simpa using (fun (n p : M) (h : (ℒₒᵣ).IsSemisentence n p) => direct_closed h)

theorem directTest_quote (σ : ArithmeticSentence) :
    Holds (directTest T) (code σ : V) ↔ Provable T (⌜translation.translate σ⌝ : V) := by
  rw [directTest_iff, code_quote]
  have h := direct_quote (V := V) σ
  rw [Nat.cast_zero] at h
  rw [h]

theorem direct_exact : Exact (directTest T) T := by
  intro σ
  simpa [provable_iff_provable] using directTest_quote (V := ℕ) T σ

theorem quoted_comparison (base : 𝗭 ⊆ T) (p : Prenex) :
    𝗜𝚺₁ ⊢ (directTest T).val/[↑(code p.val)] 🡘 (proofTest T).val/[↑(code p.val)] := by
  apply Arithmetic.complete.{0}
  intro M _ _
  simpa [models_iff, Holds] using
    (directTest_quote (V := M) T p.val).trans (proofTest_at base p).symm

theorem diagonal_iff :
    (ℕ↓[ℒₒᵣ] ⊧ sentence syntaxTests (directTest Iteration.theory)) ↔
      ∀ i, ArithmeticReflection (Iteration.single i) :=
  intended_iff syntax_correct (direct_exact _)

end Cardinals.Triples.UniformOmega
end
