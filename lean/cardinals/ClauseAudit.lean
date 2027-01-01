module

import Cardinals.Triples.ClauseRecipes
import Cardinals.Triples.ClausePacked
import Cardinals.Triples.ClauseCons
import Cardinals.Triples.ClauseBits
import Cardinals.Triples.ClauseOrientation
import Cardinals.Triples.ClauseInstance
import Cardinals.Triples.ClauseExtract
import Cardinals.Triples.ClauseRequest
import Cardinals.Triples.ClauseWitness
import Cardinals.Triples.ClauseQuantifiers
import Cardinals.Triples.ClausePair
import Cardinals.Triples.ClauseBooleans
import Cardinals.Triples.ClauseLiterals
import Cardinals.Triples.ClauseAtoms
import Cardinals.Triples.ClauseNumerals
import Cardinals.Triples.ClauseTruth
import Cardinals.Triples.ClauseDelivery
import Cardinals.Triples.ClauseCuts
import Cardinals.Triples.ClauseStart
import Cardinals.Triples.ClauseAddresses
import Cardinals.Triples.ClauseDescent
import Cardinals.Triples.ClauseRecord
import Cardinals.Triples.ClauseTraces
import Cardinals.Triples.ClauseSeparation
import Cardinals.Triples.ClauseModel
import Cardinals.Triples.ClauseScript
import Cardinals.Triples.ClauseResult
import Cardinals.Triples.ClauseDual
import Cardinals.Triples.ClausePadding
import Cardinals.Triples.ClauseBiconditional
import Cardinals.Triples.ClauseExpress
import Cardinals.Triples.ClauseTemporary
import Cardinals.Triples.ClauseTransfer
import Cardinals.Triples.ClauseClosure
import Cardinals.Triples.ClauseUniform
import Cardinals.Triples.ClauseTransitivity
import Cardinals.Triples.ClauseEnclose
import Cardinals.Triples.ClauseUniversal
import Cardinals.Triples.ClauseBounds
import Cardinals.Triples.ClauseUnion
import Cardinals.Triples.ClauseLower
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

#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.kit_recipes
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.recipes
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.instance_clash
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.extract_instance
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Progress.not_rejected
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Progress.witness
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Progress.quantifiers
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Realized.booleans
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Realized.atoms
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Realized.numerals
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.truth_in_model
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.satisfaction_in_model
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Seen.delivery
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.separated_open
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.separated_truth
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Seen.descent
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Seen.record
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Realized.traces
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Traces.separation
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.traces_in_model
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.script_in_model
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.separations_in_model
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Compositional.dual
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Compositional.padding
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Compositional.separation_iff
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Realized.temporary
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Active.complete_model
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Active.forces_separation
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Realized.active
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Realized.separates
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.separation_with_history
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.separation_in_model
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Realized.universal
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Active.forces_enclosure
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Realized.enclosures
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.unions_of_separation
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Realized.bottom
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.fragment_with_history
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.fragment_in_model
