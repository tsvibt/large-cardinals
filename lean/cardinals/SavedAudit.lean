module

import Cardinals.Triples.SavedCut
import Cardinals.Triples.SavedMotion
import Cardinals.Triples.SavedImage
import Cardinals.Triples.SavedFixed
import Cardinals.Triples.SavedEdges
import Cardinals.Triples.SavedJob
import Cardinals.Triples.SavedHeader
import Cardinals.Triples.SavedShift
import Cardinals.Triples.SavedLaws
import Cardinals.Triples.SavedCompose
import Cardinals.Triples.SavedPredicate
import Cardinals.Triples.SavedRead
import Cardinals.Triples.SavedEntry
import Cardinals.Triples.SavedObservations
import Cardinals.Triples.SavedSource
import Cardinals.Triples.SavedMeta
import Cardinals.Triples.SavedTransport
import Cardinals.Triples.SavedMove
import Cardinals.Triples.SavedIncrease
import Cardinals.Triples.SavedRollback
import Cardinals.Triples.SavedFields
import Cardinals.Triples.SavedWrites
import Cardinals.Triples.SavedCurrent
import Cardinals.Triples.SavedPast
import Cardinals.Triples.SavedRequest
import Cardinals.Triples.SavedSeed
import Cardinals.Triples.SavedBegin
import Cardinals.Triples.SavedResult
import Cardinals.Triples.SavedLabel
import Cardinals.Triples.SavedMatrix
import Cardinals.Triples.SavedBinder
import Cardinals.Triples.SavedProgram
import Cardinals.Triples.SavedNumerals
import Cardinals.Triples.SavedModel
import Cardinals.Triples.SavedWitness
import Cardinals.Triples.SavedAbsent
import Cardinals.Triples.SavedDecision
import Cardinals.Triples.SavedDelay
import Cardinals.Triples.SavedDelivery
import Cardinals.Triples.SavedBound
import Cardinals.Triples.SavedReadback
import Cardinals.Triples.SavedUniform
import Cardinals.Triples.SavedSeparate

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

#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Wide.compose
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.send_edge
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Job.using_word
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Job.shift_def
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Job.stationary
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Job.comp
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.varying_arith
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Job.read_def
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Job.mem_obs
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Job.laws
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Job.fits
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Job.fields
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Job.admit
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Job.writes
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Job.current
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Job.past
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Job.request
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Job.begin_record
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Job.mark_iff
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Job.exclusions
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Job.obtain_label
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Common.stable
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Common.safe
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Common.program
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Common.in_model
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Common.found
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Common.absent
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Common.signs_exact
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Common.answers
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.delayed
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Job.delivery
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Common.collect
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Common.enough
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Common.readback
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Common.uniform
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Common.separate
