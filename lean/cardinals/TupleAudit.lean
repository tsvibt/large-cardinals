module

import Cardinals.Triples.TupleLookup
import Cardinals.Triples.TupleMap
import Cardinals.Triples.TupleDomain
import Cardinals.Triples.TupleFrames
import Cardinals.Triples.TupleContext
import Cardinals.Triples.TupleTerms
import Cardinals.Triples.TuplePull
import Cardinals.Triples.TupleTables
import Cardinals.Triples.TupleFields
import Cardinals.Triples.TupleAtoms
import Cardinals.Triples.TuplePrimitives
import Cardinals.Triples.TupleLiterals
import Cardinals.Triples.TupleTrial
import Cardinals.Triples.TupleFill
import Cardinals.Triples.TupleGround
import Cardinals.Triples.TupleNumeric
import Cardinals.Triples.TupleRealize
import Cardinals.Triples.TupleRows
import Cardinals.Triples.TupleFilter
import Cardinals.Triples.TupleChecked
import Cardinals.Triples.TupleSpine
import Cardinals.Triples.TupleEligible
import Cardinals.Triples.TupleQualified
import Cardinals.Triples.TupleZero
import Cardinals.Triples.TupleSubstitute
import Cardinals.Triples.TuplePredecessor
import Cardinals.Triples.TupleArithmetic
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

#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.tailAt_def
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.tail_shift
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.item_shift
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.unique
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.moved_maps
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.moved_item
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.domain_next
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.push_item
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.bounded
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.describes_iff
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.frames
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.allTest
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.scope_next
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.enough
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.position_lt
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Matches.push
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Matches.args
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Projection.denial
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Projection.safe
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.on_arguments
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.tabulate_def
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.uniform
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.fields_def
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.field_world
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.answers_def
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.decode_atom
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.assemble
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.primitives
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.literals
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.verify_trial
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.compile_on
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.from_array
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.populate
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Matches.everywhere
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Numeric.domain_iff
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Numeric.value_push
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Numeric.guard_holds
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Numeric.safe
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Numeric.bottom
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Numeric.indices
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Numeric.realize
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.project_three
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Row.bottom
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Row.safe
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Row.coordinates
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Row.independent
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Row.good_def
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Row.check_def
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Row.screened
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Row.enforced
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Row.on_screened
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.Room.six
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.compile_domains
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Cell.Shape.push
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Cell.transfer
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Cell.congruent
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Cell.shape_of
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Cell.eligibility
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Cell.guard_iff
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Cell.automatic
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Cell.triples
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Cell.compile_cells
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Cell.zero_at
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Cell.is_base
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Cell.smaller_push
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Cell.change_column
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Cell.substitute
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Cell.deny_at_zero
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Cell.predecessor_safe
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Cell.compile_predecessor
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Cell.numerical
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Cell.reads_at
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Cell.transport_arithmetic
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Cell.arithmetic_safe
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Cell.compile_auxiliary
