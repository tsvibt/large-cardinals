module

import Cardinals.Triples.HigherScheme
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

-- One PA proof per fixed choice of the three lists and the depth.
example (ps : List SetTheorySentence) (ts : List CodedPair.Test)
    (qs : List (ℕ × SetTheorySemisentence 4)) (n : ℕ) (hz : ∀ σ ∈ ps, σ ∈ 𝗭𝗙) :
    𝗣𝗔 ⊢ (Cardinals.Triples.Code.presentation false).sentence 🡒
      Cardinals.Triples.Reflection.sentence Cardinals.Triples.Reflection.syntaxTests
        (Cardinals.Triples.Reflection.proofTest (extendZF {∀¹ (CodedPair.finds (Higher.tower ps ts qs n))})) :=
  f_implies_higher_reflection ps ts qs n hz

example (ps : List SetTheorySentence) (ts : List CodedPair.Test)
    (qs : List Higher.Query) (n : ℕ) (hz : ∀ σ ∈ ps, σ ∈ 𝗭𝗙)
    (f : ∀ l : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin l → Fin k, T.IsF p)
    (σ : ArithmeticSentence) (hs : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ)
    (pr : (𝗭𝗙 ∪ ({Higher.assertion ps ts qs n} : SetTheory)) ⊢
      Cardinals.Omega.translation.translate σ) : ℕ↓[ℒₒᵣ] ⊧ σ := by
  apply higher_reflection_of_triples ps ts qs n hz f σ hs
  simpa only [extendZF,Finset.coe_singleton] using pr

-- A single rank segment simultaneously works for every standard matrix.
example (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ∃ (W : Type) (_ : SetStructure W) (_ : Nonempty W) (_ : W↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
      (κ : W), Huge.UncountableCardinal κ ∧
      ∀ (R : SetTheorySemisentence 4) (m : ℕ), let w := Height.level κ;
        ∀ p ∈ w, ∀ b ∈ w,
          (∀ x ∈ b, ∃ y ∈ w, W ⊧/![w,p,x,y,Higher.layer w m] (CodedPair.within R)) →
          ∃ z ∈ w, ∀ x ∈ b, ∃ y ∈ z, W ⊧/![w,p,x,y,Higher.layer w m] (CodedPair.within R) := by
  obtain ⟨_,W,_,_,_,_,_,zw,_,κ,_,_,unc,_,sim⟩ := higher_model_of_triples f
  refine ⟨W,inferInstance,inferInstance,zw,κ,unc,fun R m => ?_⟩
  simpa only [Higher.Collection,Higher.localTest_iff] using sim.1 R m

#print axioms Cardinals.Triples.f_implies_zf_reflection
#print axioms Cardinals.Triples.f_implies_extension_reflection
#print axioms Cardinals.Triples.f_implies_rank_tower_reflection
#print axioms Cardinals.Triples.height_of_triples
#print axioms Cardinals.Triples.ambient_pair_of_triples
#print axioms Cardinals.Triples.indiscernibles_of_triples
#print axioms Cardinals.Triples.f_implies_ambient_reflection
#print axioms Cardinals.Triples.Higher.collect_inside
#print axioms Cardinals.Triples.Higher.meet_step
#print axioms Cardinals.Triples.higher_model_of_triples
#print axioms Cardinals.Triples.f_implies_higher_reflection
#print axioms Cardinals.Triples.higher_reflection_of_triples

-- The external scheme and the separate PA result for each finite fragment.
example (S : Finset SetTheorySentence) (h : (S : SetTheory) ⊆ Higher.theory) :
    𝗣𝗔 ⊢ F 🡒 extensionReflection S := f_implies_higher_fragment S h

example (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p)
    (σ : ArithmeticSentence) (hs : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ)
    (pr : Higher.theory ⊢ Cardinals.Omega.translation.translate σ) : ℕ↓[ℒₒᵣ] ⊧ σ :=
  higher_scheme_of_triples f σ hs pr

#print axioms Cardinals.Triples.f_implies_higher_fragment
#print axioms Cardinals.Triples.higher_scheme_of_triples
#print axioms Cardinals.Triples.higher_scheme_satisfiable
