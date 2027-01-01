module

import Cardinals.Triples.PriorList
import Cardinals.Triples.PriorBits
import Cardinals.Triples.PriorAtoms
import Cardinals.Triples.PriorInputs
import Cardinals.Triples.PriorBind
import Cardinals.Triples.PriorStep
import Cardinals.Triples.PriorInduction
import Cardinals.Triples.PriorPack
import Cardinals.Triples.PriorRelation
import Cardinals.Triples.PriorPredecessor
import Cardinals.Triples.PriorBank
import Cardinals.Triples.PriorAppend
import Cardinals.Triples.PriorGate
import Cardinals.Triples.PriorGuard
import Cardinals.Triples.PriorDirect
import Cardinals.Triples.PriorEffect
import Cardinals.Triples.PriorReads
import Cardinals.Triples.PriorInstall
import Cardinals.Triples.PriorSupport
import Cardinals.Triples.PriorModel
import Cardinals.Triples.PriorSize
import Cardinals.Triples.PriorFlag
import Cardinals.Triples.PriorArith
import Cardinals.Triples.PriorIndex
import Cardinals.Triples.PriorUniform
import Cardinals.Triples.PriorFour
import Cardinals.Triples.PriorLookup
import Cardinals.Triples.PriorAgain
import Cardinals.Triples.PriorReuse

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

#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.next_order
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.rises_def
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.iff_pair
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.leaf
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.Kit.join
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.Kit.bind
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.Kit.step
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.Kit.induction
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.packed_growth
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.first
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.second
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.build
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.append_inc
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.program
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.under_guard
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.effect
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.records
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.install
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.numerical
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.in_model
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.bound_all
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.result_def
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.entry_iff
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.catalog
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.uniform_in_model
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.four
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.lookup
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.reserve_in_model
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.advance
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.twice_in_model
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.fill
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.reuse
