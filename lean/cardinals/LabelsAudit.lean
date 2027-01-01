module

import Cardinals.Triples.LabelStages
import Cardinals.Triples.LabelOrder
import Cardinals.Triples.LabelMaps
import Cardinals.Triples.LabelGate
import Cardinals.Triples.LabelPool
import Cardinals.Triples.LabelSlots
import Cardinals.Triples.LabelFields
import Cardinals.Triples.LabelAnswers
import Cardinals.Triples.LabelPack
import Cardinals.Triples.LabelTests
import Cardinals.Triples.LabelTrace
import Cardinals.Triples.LabelMonotone
import Cardinals.Triples.LabelSource
import Cardinals.Triples.LabelTimes
import Cardinals.Triples.LabelAssembly
import Cardinals.Triples.LabelAdmission
import Cardinals.Triples.LabelMetadata
import Cardinals.Triples.LabelGround
import Cardinals.Triples.LabelNumbers
import Cardinals.Triples.LabelRollback
import Cardinals.Triples.LabelExample
import Cardinals.Triples.LabelPresent
import Cardinals.Triples.LabelLow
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

#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Scheme.table_def
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Scheme.correct
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Scheme.unique
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.lower_lt
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.action_iff
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Filter.valid_def
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Filter.prior_iff
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Filter.system
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Filter.bit
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Filter.comparison_arith
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Filter.rollback
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Filter.not_lower
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.duplicate
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.pack
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Filter.reading
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Filter.extensional
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Filter.includes_iff
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Filter.increasing
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Filter.pair_rollback
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Filter.pair_arith
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Source.index_def
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Source.unique
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Source.safe
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Source.admit
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Source.index_jump
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.field_eq
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Better.field
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Ground.admit
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Ground.payload
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Ground.decode
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Filter.old_range
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Ground.number
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Ground.present_bound
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Ground.exact_domain
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Ground.push_number
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Ground.qualified
#print axioms Cardinals.Triples.Code.Internal.LabelsPA.Ground.answers
