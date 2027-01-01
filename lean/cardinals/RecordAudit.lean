module

import Cardinals.Triples.RecordSource
import Cardinals.Triples.RecordFlags
import Cardinals.Triples.RecordViews
import Cardinals.Triples.RecordPresent
import Cardinals.Triples.RecordImages
import Cardinals.Triples.RecordMeaning
import Cardinals.Triples.RecordOrder
import Cardinals.Triples.RecordRollback
import Cardinals.Triples.RecordDenials
import Cardinals.Triples.RecordScreen
import Cardinals.Triples.RecordData
import Cardinals.Triples.RecordBoundary
import Cardinals.Triples.RecordBounds
import Cardinals.Triples.RecordFixed
import Cardinals.Triples.RecordGate
import Cardinals.Triples.RecordAdmission
import Cardinals.Triples.RecordInstall
import Cardinals.Triples.RecordExact
import Cardinals.Triples.RecordRange
import Cardinals.Triples.RecordTests
import Cardinals.Triples.RecordRead
import Cardinals.Triples.RecordCompute
import Cardinals.Triples.RecordCurrent
import Cardinals.Triples.RecordInputs
import Cardinals.Triples.RecordRequest
import Cardinals.Triples.RecordProgram
import Cardinals.Triples.RecordRule
import Cardinals.Triples.RecordResult
import Cardinals.Triples.RecordDenialImage
import Cardinals.Triples.RecordReject
import Cardinals.Triples.RecordDecode
import Cardinals.Triples.RecordEndpoint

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

#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.headers
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.write_def
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.built_laws
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.unchanged
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.response
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.flags_move
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.first_exact
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.hits
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.guard_up
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.guard_down
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.pos_up
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.neg_up
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.immediate
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.rollback
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.order_ready
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.denials
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.column_check
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.screen
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.prefix_eq
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.origin_eq
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.boundary_le
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.outside_fixed
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.returns
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.fits
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.stable
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.coherent
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.upward
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.old
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.shape
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.checks
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.index_def
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.admit
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.unique
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.positive_index
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.jump_index
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.push_index
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.qualify
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.plain_ready
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.prepared
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.install_record
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.install_from_rules
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.read_index
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Layout.compare_top
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Layout.outside_iff
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Layout.rangeTest
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Layout.lowTest
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Layout.pass_read
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Layout.readTest
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Layout.compile
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Layout.meaning
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Layout.ready
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Layout.ready_plain
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Layout.unique_plain
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Current.withPair
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Current.pull
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Current.denial
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.input_rollback
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.raw_at
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.Request.pull_hit
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.Request.room
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.Request.dual
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.Request.signed
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.Request.rule
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.Request.costs
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.Request.installed
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.deny_image
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.Request.reject
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.Request.decode
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Records.Plan.Request.endpoint
