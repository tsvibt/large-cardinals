module

import Cardinals.Triples.InnerLower
import Cardinals.Triples.InnerConsistency
import Cardinals.Triples.InnerPair
meta import Lean

open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, _) in env.constants do
    unless (`Cardinals).isPrefixOf name do continue
    let ax ← collectAxioms name
    for a in ax do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "{name} depends on unexpected axiom {a}"
    count := count + 1
  if count == 0 then throwError "no project declarations found"
  logInfo m!"Checked axiom dependencies for {count} declarations in Cardinals."

open Cardinals Cardinals.Triples FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

-- State both end points without either of the new proof interfaces.
example : 𝗣𝗔 ⊢ (Cardinals.Triples.Code.presentation false).sentence 🡒
    Cardinals.Triples.Reflection.sentence Cardinals.Triples.Reflection.syntaxTests
      (Cardinals.Triples.Reflection.proofTest 𝗭𝗙) := f_implies_zf_reflection

example (h : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p)
    (σ : ArithmeticSentence) (hs : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ)
    (d : 𝗭𝗙 ⊢ Cardinals.Omega.translation.translate σ) : ℕ↓[ℒₒᵣ] ⊧ σ :=
  zf_reflection_of_triples h σ hs d

open FFL.FirstOrder.Arithmetic.Bootstrapping

example : 𝗣𝗔 ⊢ (Cardinals.Triples.Code.presentation false).sentence 🡒
    ∼provabilityPred 𝗭𝗙 ⊥ := f_implies_con_zf

open Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile

#print axioms Matrix.InnerTable.truth
#print axioms Bottom.Interior.represents
#print axioms Bottom.Interior.Interpretation.replacement
#print axioms Bottom.Interior.Interpretation.proof
#print axioms Bottom.paired_model
#print axioms Bottom.bounded_zf
#print axioms Bottom.zf_satisfiable
#print axioms Bottom.zf_sound
#print axioms Bottom.Interior.Interpretation.denotes
#print axioms Bottom.Interior.val_omega
#print axioms Bottom.Interior.compare_recursions
#print axioms Bottom.Interior.lift_surj
#print axioms Bottom.zf_readback
#print axioms Cardinals.Triples.f_implies_con_zf
#print axioms Cardinals.Triples.f_implies_zf_reflection
#print axioms Cardinals.Triples.zf_reflection_of_triples

-- Expand the elementary range statement, including both closure conditions.
example (h : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ∃ (U W : Type) (_ : SetStructure U) (_ : SetStructure W) (_ : Nonempty U) (_ : Nonempty W),
      (U↓[ℒₛₑₜ] ⊧* 𝗭𝗙) ∧ (W↓[ℒₛₑₜ] ⊧* 𝗭𝗙) ∧ ∃ j : U → W,
      (∀ ⦃n⦄ (φ : SetTheorySemisentence n) (e : Fin n → U), (U ⊧/e φ) ↔ (W ⊧/(j ∘ e) φ)) ∧
      (∀ u v, v ∈ j u → ∃ z, j z = v) ∧ (∀ u v, v ⊆ j u → ∃ z, j z = v) ∧
      ∃ w : W, (∀ v : W, v ∈ w ↔ ∃ u, j u = v) ∧ ¬∃ u, j u = w :=
  elementary_pair_of_triples h

#print axioms Matrix.InnerTable.compare
#print axioms Bottom.Interior.elementary
#print axioms Bottom.Interior.range_set
#print axioms Bottom.elementary_regions
#print axioms Cardinals.Triples.elementary_pair_of_triples
