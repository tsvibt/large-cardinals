module

import Cardinals.Triples.MatrixPrefix
import Cardinals.Triples.MatrixCode
import Cardinals.Triples.MatrixTable
import Cardinals.Triples.MatrixFrame
import Cardinals.Triples.MatrixRead
import Cardinals.Triples.MatrixReject
import Cardinals.Triples.MatrixLaw
import Cardinals.Triples.MatrixInduction
import Cardinals.Triples.MatrixAppend
import Cardinals.Triples.MatrixProduce
import Cardinals.Triples.MatrixSigns
import Cardinals.Triples.MatrixSafety
import Cardinals.Triples.MatrixSelect
import Cardinals.Triples.MatrixDirectory
import Cardinals.Triples.MatrixBudget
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

#print axioms Cardinals.Triples.Code.Internal.MatrixPA.clip_bound
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.get_clip
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.clean_clip
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.small
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.test_def
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.earlier
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.no_forward
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.equation
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.bounded_labels
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Bounded.prod
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.same_action
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Bounded.frame
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.pack_leaf
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Line.leaf
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Line.copy
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Line.meet
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Line.project
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Line.failure
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Line.reject
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.good_iff
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Rule.realize
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Typed.good
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Typed.computes
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.append
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Extends.restrict
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Extends.test_iff
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.load_leaf
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Stored.keep
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Produce.reject
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Produce.project
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Produces.outputs
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Produces.conj
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Produces.existential
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.load_readings
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.compile_low
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Packet.iff_clear
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.directory_safe
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.LocalCheck.clear
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Run.excludes
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.opposite
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Packet.keep
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.record
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.scale_exists
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Scale.room
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.join_at
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.bind_at
