module

import Cardinals.Triples.SignCompression
import Cardinals.Triples.SignRules
import Cardinals.Triples.SignBinders
import Cardinals.Triples.SignRecords
import Cardinals.Triples.SignTrace
import Cardinals.Triples.SignWitness
import Cardinals.Triples.SignUniform
import Cardinals.Triples.SignProgram
import Cardinals.Triples.SignInduction
import Cardinals.Triples.SignSelection
import Cardinals.Triples.SignLeaves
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

#print axioms Cardinals.Triples.Code.Internal.Signs.Stops.force
#print axioms Cardinals.Triples.Code.Internal.Signs.Safe.pad
#print axioms Cardinals.Triples.Code.Internal.Signs.Safe.replace
#print axioms Cardinals.Triples.Code.Internal.Signs.Cross.safe
#print axioms Cardinals.Triples.Code.Internal.Signs.Safe.conj
#print axioms Cardinals.Triples.Code.Internal.Signs.Safe.guarded
#print axioms Cardinals.Triples.Code.Internal.Signs.Safe.existential
#print axioms Cardinals.Triples.Code.Internal.Signs.literal
#print axioms Cardinals.Triples.Code.Internal.Signs.Safe.excludes
#print axioms Cardinals.Triples.Code.Internal.Signs.Safe.costs
#print axioms Cardinals.Triples.Selection.Plan.together
#print axioms Cardinals.Triples.Selection.Requests.Reject.exactAt
#print axioms Cardinals.Triples.Selection.Names.slot_def
#print axioms Cardinals.Triples.Selection.Names.Reads.at_example
#print axioms Cardinals.Triples.Selection.Names.Reads.at_counterexample
#print axioms Cardinals.Triples.Selection.Compiler.uniform
#print axioms Cardinals.Triples.Selection.Compiler.realize
#print axioms Cardinals.Triples.Code.Internal.Signs.Instruction.check
#print axioms Cardinals.Triples.Code.Internal.Signs.Program.good_def
#print axioms Cardinals.Triples.Code.Internal.Signs.Program.correct
#print axioms Cardinals.Triples.Code.Internal.Signs.Program.output
#print axioms Cardinals.Triples.Selection.Opposite.of_runs
#print axioms Cardinals.Triples.Code.Internal.Signs.installed
#print axioms Cardinals.Triples.Code.Internal.Signs.record
