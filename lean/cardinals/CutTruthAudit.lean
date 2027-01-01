module

import Cardinals.Triples.CutTruthRoom
import Cardinals.Triples.CutTruthTest
import Cardinals.Triples.CutTruthReject
import Cardinals.Triples.CutTruthBook
import Cardinals.Triples.CutTruthSchedule
import Cardinals.Triples.CutTruthCompress
import Cardinals.Triples.CutTruthSupport
import Cardinals.Triples.CutTruthWitness
import Cardinals.Triples.CutTruthFormula
import Cardinals.Triples.CutTruthCatalog
import Cardinals.Triples.CutTruthInterpret
import Cardinals.Triples.CutTruthResult
import Cardinals.Triples.CutTruthModel
import Cardinals.Triples.CutTruthLast
import Cardinals.Triples.CutTruthSuccessor
import Cardinals.Triples.CutTruthEquality
import Cardinals.Triples.CutTruthQuotient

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

#print axioms Cardinals.Triples.Selection.CutTruth.space_iff
#print axioms Cardinals.Triples.Selection.CutTruth.seed
#print axioms Cardinals.Triples.Selection.CutTruth.Test.pass
#print axioms Cardinals.Triples.Selection.CutTruth.Test.rejects_iff
#print axioms Cardinals.Triples.Selection.CutTruth.values_local
#print axioms Cardinals.Triples.Selection.CutTruth.Book.branch_ar
#print axioms Cardinals.Triples.Selection.CutTruth.Book.initial_open
#print axioms Cardinals.Triples.Selection.CutTruth.Book.decide
#print axioms Cardinals.Triples.Selection.CutTruth.pull
#print axioms Cardinals.Triples.Selection.CutTruth.Book.alternative
#print axioms Cardinals.Triples.Selection.CutTruth.Book.selected_iff
#print axioms Cardinals.Triples.Selection.CutTruth.Book.negative_iff
#print axioms Cardinals.Triples.Selection.CutTruth.Book.conjuncts
#print axioms Cardinals.Triples.Selection.CutTruth.Book.witness
#print axioms Cardinals.Triples.Selection.CutTruth.Book.some_iff
#print axioms Cardinals.Triples.Selection.CutTruth.get_values
#print axioms Cardinals.Triples.Selection.CutTruth.Form.catalog
#print axioms Cardinals.Triples.Selection.CutTruth.Book.truth_iff
#print axioms Cardinals.Triples.Selection.CutTruth.Book.names_ar
#print axioms Cardinals.Triples.Selection.CutTruth.Book.relation_ar
#print axioms Cardinals.Triples.Selection.CutTruth.Book.correct
#print axioms Cardinals.Triples.Selection.CutTruth.selected_in_model
#print axioms Cardinals.Triples.Selection.CutTruth.last_value
#print axioms Cardinals.Triples.Selection.CutTruth.gains
#print axioms Cardinals.Triples.Selection.CutTruth.Successors.step_truth
#print axioms Cardinals.Triples.Selection.CutTruth.Successors.successor_in_model
#print axioms Cardinals.Triples.Selection.CutTruth.Successors.cut_fails
#print axioms Cardinals.Triples.Selection.CutTruth.Book.congruent
#print axioms Cardinals.Triples.Selection.CutTruth.Interpretation.reduced_def
#print axioms Cardinals.Triples.Selection.CutTruth.Congruent.represent
#print axioms Cardinals.Triples.Selection.CutTruth.Congruent.equality
#print axioms Cardinals.Triples.Selection.CutTruth.Congruent.descend
#print axioms Cardinals.Triples.Selection.CutTruth.equality_in_model
