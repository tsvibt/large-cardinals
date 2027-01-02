module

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

#print axioms Cardinals.Triples.stageUnion_satisfiable_of_triples
#print axioms Cardinals.Triples.StageUnion.descent
#print axioms Cardinals.Triples.StageUnion.cover
#print axioms Cardinals.Triples.StageUnion.reduce
#print axioms Cardinals.Triples.stageUnion_reflection_of_triples
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom.Restriction.stageUnion_evaluation
#print axioms Cardinals.Triples.stageList_axioms
#print axioms Cardinals.Triples.stageListReflection_iff
#print axioms Cardinals.Triples.f_implies_stageListReflection

example : (∅ : SetTheory) ⊆ StageUnion.bounded 0 := Set.empty_subset _
example : Construct.strongAssertion ∈ StageUnion.bounded 0 :=
  Or.inr ⟨0,le_rfl,Construct.stageAssertion_zero⟩
example : stageListTheory [] = 𝗭𝗙𝗖 := by
  ext σ
  simp [stageListTheory]
example : 𝗣𝗔 ⊢ F 🡒 stageListReflection [] := f_implies_stageListReflection []
example : 𝗣𝗔 ⊢ F 🡒 stageListReflection [0,2,0] := f_implies_stageListReflection _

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

example : 𝗣𝗔 ⊢ F 🡒 (∀¹ StageUnion.belowFormula) := StageUnion.f_implies_all_bounds
example : 𝗣𝗔 ⊢ F 🡒 StageUnion.reflection := StageUnion.f_implies_reflection
