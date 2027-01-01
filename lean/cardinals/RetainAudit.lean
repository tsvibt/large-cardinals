module

import Cardinals.Triples.RetainLanding
import Cardinals.Triples.RetainSource
import Cardinals.Triples.RetainLaw
import Cardinals.Triples.RetainCode
import Cardinals.Triples.RetainTest
import Cardinals.Triples.HistoryRange
import Cardinals.Triples.HistoryChoose
import Cardinals.Triples.HistoryTrial
import Cardinals.Triples.HistoryTransport
import Cardinals.Triples.HistoryRequest
import Cardinals.Triples.HistoryResolve
import Cardinals.Triples.HistoryPrefix
import Cardinals.Triples.HistoryFill
import Cardinals.Triples.HistoryExecute
import Cardinals.Triples.HistoryCommon
import Cardinals.Triples.HistoryModel
import Cardinals.Triples.HistoryLevels
import Cardinals.Triples.HistoryNames
import Cardinals.Triples.HistoryCoherence
import Cardinals.Triples.HistoryQuery
import Cardinals.Triples.HistoryLater
import Cardinals.Triples.HistoryRead
import Cardinals.Triples.HistoryDistinct
import Cardinals.Triples.HistoryFinal
import Cardinals.Triples.HistoryJoint
import Cardinals.Triples.HistoryCurrent
import Cardinals.Triples.HistoryFresh
import Cardinals.Triples.RetainLedger
import Cardinals.Triples.RetainArray
import Cardinals.Triples.RetainDecision
import Cardinals.Triples.RetainInitial
import Cardinals.Triples.RetainAppend
import Cardinals.Triples.RetainBelow
import Cardinals.Triples.RetainInstall
import Cardinals.Triples.RetainExtend
import Cardinals.Triples.RetainRead
import Cardinals.Triples.RetainModel
import Cardinals.Triples.RetainBind
import Cardinals.Triples.RetainInputs
import Cardinals.Triples.RetainOutcome
import Cardinals.Triples.RetainOpen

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

#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Landing.then_move
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Landing.factor
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Landing.carry
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.SavedRecord.Job.land_source
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.land_available
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.durable
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.durable_def
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.carry_record
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.keep
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.record_pass
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.record_read
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.ledger_def
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.ledger_read
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.kept_land
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.kept_step
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.array_move
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.ledger_land
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.ledger_step
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.sharing
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.ledger_decide
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.collect_records
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.ledger_in_model
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.append_kept
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.earlier_final
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.earlier_move
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.covered
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.put_saved
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.extend_ledger
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.read_added
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.extend_in_model
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.retain_choice
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.decide_and_extend
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.next_tuple
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.result_iff
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.at_bounds
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.open_decision
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.last_retained
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.fresh_in_model
