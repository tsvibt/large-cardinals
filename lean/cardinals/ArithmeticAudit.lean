module

import Cardinals.Triples.ArithLeast
import Cardinals.Triples.ArithCut
import Cardinals.Triples.ArithMotion
import Cardinals.Triples.ArithImage
import Cardinals.Triples.ArithFixed
import Cardinals.Triples.ArithTable
import Cardinals.Triples.ArithObservations
import Cardinals.Triples.ArithSource
import Cardinals.Triples.ArithMeta
import Cardinals.Triples.ArithTruth
import Cardinals.Triples.ArithOrder
import Cardinals.Triples.ArithFields
import Cardinals.Triples.ArithExact
import Cardinals.Triples.ArithBits
import Cardinals.Triples.ArithSeed
import Cardinals.Triples.ArithQuery
import Cardinals.Triples.ArithInstance
import Cardinals.Triples.ArithModel
import Cardinals.Triples.ArithProgram
import Cardinals.Triples.ArithLiteral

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

#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.has_min
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.pick_def
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.move_def
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.target_comp
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.ReadyAt.push
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.fixed_at
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.still
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.compose
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.Trial.mem_obs
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.Trial.obs_def
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.Trial.laws
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.Trial.fits
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.Trial.answer
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.Trial.increase
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.Trial.old
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.Trial.fields
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.Trial.ready
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.Trial.index_def
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.Trial.admit
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.Trial.reads
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.Trial.install
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.Trial.seed_ok
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.Trial.planted
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.Trial.exact_index
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.Trial.exact_image
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.Trial.realize
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.Trial.number
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.Trial.evaluate
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.in_model
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.equality
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.before_trial
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.with_program
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.Trial.literal
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.ArithmeticRecord.Trial.negative_literal
