module

import Cardinals.Triples.SyntaxAddress
import Cardinals.Triples.SyntaxBank
import Cardinals.Triples.SyntaxBlocks
import Cardinals.Triples.SyntaxCompile
import Cardinals.Triples.SyntaxGates
import Cardinals.Triples.SyntaxLayout
import Cardinals.Triples.SyntaxDecode
import Cardinals.Triples.SyntaxEvaluate
import Cardinals.Triples.SyntaxCertificate
import Cardinals.Triples.SyntaxResult
import Cardinals.Triples.SyntaxAllowances
import Cardinals.Triples.SyntaxLeaves
import Cardinals.Triples.SyntaxCombine
import Cardinals.Triples.SyntaxInputs
import Cardinals.Triples.SyntaxCorrect
import Cardinals.Triples.SyntaxOutput
import Cardinals.Triples.SyntaxSupply
import Cardinals.Triples.SyntaxSelect
import Cardinals.Triples.SyntaxPrimitive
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

#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.byCode
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.unique
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.rows_exist
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.compiled
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.compile_def
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.Rows.atRow
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.At.project
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.Rows.common
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.Rows.rel
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.Rows.universal
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.ConjBlock.eval
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.BindBlock.eval
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.row_iff
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.listed
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.cert_def
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.Site.packet
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.Site.iff_cert
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.schedule_exists
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.Atom.pad
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.ConjBlock.combine
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.BindBlock.combine
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.Inputs.step
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.Inputs.correct
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.Inputs.clear
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.bitAt_def
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.Inputs.excludes
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.compiled_exclusions
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.pack_all
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.supply
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.Packed.trial_eq
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.Packed.atom
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.Inputs.packet
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.Observation.excludes
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.opposite
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.share_def
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.Primitives.inputs
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Syntax.compile_all
