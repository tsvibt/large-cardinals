module

import Cardinals.Triples.ConstructFinite
import Cardinals.Triples.ConstructEnumeration
import Cardinals.Triples.SecondInternal
import Cardinals.Triples.StageInternal
import Cardinals.Triples.StageUnionInternal
import Cardinals.Triples.StageUnionCut
import Cardinals.Triples.StageUnionReduction
import Cardinals.Triples.StageBounds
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

open Cardinals.Triples.Construct

-- No assumptions beyond ZF are required for the inner ZFC model.
example (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    (World (Member (V := V) operations))↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 := inner_zfc V

-- This is the theory to which the internal PA proof applies.
example : 𝗣𝗔 ⊢ F 🡒 extensionReflection
    {SequenceReflection.assertion (Catalogue.step (program operations))} :=
  pa_reflection

-- Every arithmetic consequence, without a complexity restriction, transfers.
example (σ : ArithmeticSentence)
    (der : insert strongAssertion 𝗭𝗙𝗖 ⊢ Cardinals.Omega.translation.translate σ) :
    extendZF {premise} ⊢ Cardinals.Omega.translation.translate σ :=
  diagonal_interpreted.transfer σ der

-- The ordinary finite tables give external arithmetic soundness.
example (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p)
    (σ : ArithmeticSentence) (hs : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ)
    (pr : insert mahloAssertion 𝗭𝗙𝗖 ⊢ Cardinals.Omega.translation.translate σ) :
    ℕ↓[ℒₒᵣ] ⊧ σ := mahlo_reflection_of_triples f σ hs pr

example (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p)
    (σ : ArithmeticSentence) (hs : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 σ)
    (pr : insert strongAssertion 𝗭𝗙𝗖 ⊢ Cardinals.Omega.translation.translate σ) :
    ℕ↓[ℒₒᵣ] ⊧ σ := diagonal_reflection_of_triples f σ hs pr

-- All clubs of this model occur in the test.
example (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ∃ (M : Type) (_ : SetStructure M) (_ : Nonempty M) (_ : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖),
      ∀ a : M, IsOrdinal a → ∃ κ : M, a ∈ κ ∧ Iteration.Inaccessible κ ∧
        ∀ C : M, Iteration.Club κ C →
          ∀ b ∈ κ, ∃ y ∈ C, b ∈ y ∧ Iteration.Inaccessible y := by
  obtain ⟨M,s,ne,z,t⟩ := diagonal_model_of_triples f
  exact ⟨M,s,ne,z,fun a oa => by
    obtain ⟨κ,ak,hit⟩ := t a oa
    exact ⟨κ,ak,StrongSuccess.mahlo hit⟩⟩

#print axioms Cardinals.Triples.Catalogue.closed
#print axioms Cardinals.Triples.Construct.hereditary
#print axioms Cardinals.Triples.Construct.select_sat
#print axioms Cardinals.Triples.Construct.inner_zfc
#print axioms Cardinals.Triples.Construct.InnerClub.arithmetic_iff
#print axioms Cardinals.Triples.Construct.pa_reflection
#print axioms Cardinals.Triples.Construct.Interpreted.transfer
#print axioms Cardinals.Triples.zfc_reflection_of_triples
#print axioms Cardinals.Triples.mahlo_reflection_of_triples
#print axioms Cardinals.Triples.mahlo_satisfiable_of_triples
#print axioms Cardinals.Triples.diagonal_reflection_of_triples
#print axioms Cardinals.Triples.diagonal_satisfiable_of_triples
#print axioms Cardinals.Triples.diagonal_model_of_triples

-- Uniform internal interpretation, with the remaining unary closure
-- hypothesis explicit in the PA implication.
open Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom.Restriction

#check numeral
#check truth
#check cut_set
#check image_set
#check schemes
#check proof_budget
#check internal_model

example : (ℕ↓[ℒₒᵣ] ⊧ diagonalReflection) ↔ ArithmeticReflection diagonalTheory :=
  diagonalReflection_iff

example (h : EnumerationClosure) : 𝗣𝗔 ⊢ F 🡒 diagonalReflection :=
  diagonal_of_enumerationClosure h

example (U : SetTheory) (fin : Set.Finite U) (sub : U ⊆ diagonalTheory) :
    𝗣𝗔 ⊢ F 🡒 finiteDiagonalTest U fin :=
  f_implies_finite_diagonal_test U fin sub

#check Stack.coordinate
#check Stack.select
#check Pack.read
#check LeastIndex.collect
#check Stack.witnesses
#print axioms Cardinals.Triples.enumerationClosure
#print axioms Cardinals.Triples.f_implies_diagonalReflection
#print axioms Cardinals.Triples.Iteration.reflect_iteration
#print axioms Cardinals.Triples.TwinRegions.club_second
#print axioms Cardinals.Triples.AmbientPair.transfer_second
#print axioms Cardinals.Triples.SecondReflection.consequence
#print axioms Cardinals.Triples.Construct.unfold_secondThrough
#print axioms Cardinals.Triples.Construct.strong_of_second
#print axioms Cardinals.Triples.Construct.InnerClub.secondThrough
#print axioms Cardinals.Triples.second_model_of_triples
#print axioms Cardinals.Triples.second_satisfiable_of_triples
#print axioms Cardinals.Triples.secondReflection_iff
#print axioms Cardinals.Triples.second_reflection_of_triples
#print axioms Cardinals.Triples.f_implies_secondReflection
#print axioms Cardinals.Triples.AmbientPair.transfer_iteration
#print axioms Cardinals.Triples.Construct.InnerClub.transfer_iteration
#print axioms Cardinals.Triples.Iteration.test_succ
#print axioms Cardinals.Triples.Construct.stage_zero
#print axioms Cardinals.Triples.Construct.stage_one
#print axioms Cardinals.Triples.Construct.unfold_stage
#print axioms Cardinals.Triples.Construct.unfold_third
#print axioms Cardinals.Triples.Construct.InnerClub.stage
#print axioms Cardinals.Triples.TwinRegions.stage_height
#print axioms Cardinals.Triples.AmbientPair.transfer_stage
#print axioms Cardinals.Triples.StageReflection.consequence
#print axioms Cardinals.Triples.Construct.previous_assertion
#print axioms Cardinals.Triples.Construct.stageAssertion_iff
#print axioms Cardinals.Triples.all_stages_model_of_triples
#print axioms Cardinals.Triples.stage_model_of_triples
#print axioms Cardinals.Triples.stage_satisfiable_of_triples
#print axioms Cardinals.Triples.stageReflection_iff
#print axioms Cardinals.Triples.stage_reflection_of_triples
#print axioms Cardinals.Triples.f_implies_stageReflection
#print axioms Cardinals.Triples.third_reflection_of_triples
#print axioms Cardinals.Triples.f_implies_thirdReflection

example : 𝗣𝗔 ⊢ F 🡒 diagonalReflection := f_implies_diagonalReflection

#print axioms Cardinals.Triples.stageUnion_satisfiable_of_triples
#print axioms Cardinals.Triples.StageUnion.descent
#print axioms Cardinals.Triples.StageUnion.cover
#print axioms Cardinals.Triples.StageUnion.reduce
#print axioms Cardinals.Triples.stageUnion_reflection_of_triples
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom.Restriction.stageUnion_evaluation
#print axioms Cardinals.Triples.stageList_axioms
#print axioms Cardinals.Triples.stageListReflection_iff
#print axioms Cardinals.Triples.f_implies_stageListReflection

#print axioms Cardinals.Triples.StageUnion.code_quote
#print axioms Cardinals.Triples.StageUnion.axioms_iff
#print axioms Cardinals.Triples.StageUnion.reflection_iff
#print axioms Cardinals.Triples.StageUnion.reflection_piTwo
#print axioms Cardinals.Triples.StageUnion.sound_standard
#print axioms Cardinals.Triples.StageUnion.sound_nonstandard
#print axioms Cardinals.Triples.StageUnion.discharge
#print axioms Cardinals.Triples.StageUnion.to_sequent
#print axioms Cardinals.Triples.StageUnion.all_bounds_imply_reflection
#print axioms Cardinals.Triples.StageUnion.f_implies_below

#print axioms Cardinals.Triples.StageSupport.assemble
#print axioms Cardinals.Triples.StageSupport.slice
#print axioms Cardinals.Triples.StageSupport.at_height
#print axioms Cardinals.Triples.StageSupport.pull
#print axioms Cardinals.Triples.StageSupport.consequence
#print axioms Cardinals.Triples.StageSupport.descend
#print axioms Cardinals.Triples.StageSupport.inner_rich
#print axioms Cardinals.Triples.StageUnion.test_form
#print axioms Cardinals.Triples.StageUnion.code_sentence
#print axioms Cardinals.Triples.StageUnion.advance
#print axioms Cardinals.Triples.StageUnion.read_code
#print axioms Cardinals.Triples.StageUnion.budget
#print axioms Cardinals.Triples.StageUnion.invariant_iff
#print axioms Cardinals.Triples.StageUnion.internal_stages
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom.Restriction.allStages_evaluation
#print axioms Cardinals.Triples.StageUnion.sound_all
#print axioms Cardinals.Triples.StageUnion.f_implies_all_bounds
#print axioms Cardinals.Triples.StageUnion.f_implies_reflection
