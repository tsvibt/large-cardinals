module

import Cardinals.Triples.SavedPast
import Cardinals.Triples.SavedBegin
import Cardinals.Triples.SavedRequest
import Cardinals.Triples.PowerFace
import Cardinals.Triples.PowerHeader
import Cardinals.Triples.PowerInstall
import Cardinals.Triples.PowerEntry
import Cardinals.Triples.PowerLocation
import Cardinals.Triples.PowerKeep
import Cardinals.Triples.PowerTest
import Cardinals.Triples.PowerExtend
import Cardinals.Triples.PowerCodes
import Cardinals.Triples.PowerMeaning
import Cardinals.Triples.PowerTower
import Cardinals.Triples.PowerCopies
import Cardinals.Triples.PowerInner
import Cardinals.Triples.PowerOuter
import Cardinals.Triples.PowerRows
import Cardinals.Triples.PowerLower
import Cardinals.Triples.PowerSyntax
import Cardinals.Triples.PowerSyntaxBind
import Cardinals.Triples.PowerPatterns
import Cardinals.Triples.PowerFormulas
import Cardinals.Triples.PowerBasis
import Cardinals.Triples.PowerCoinduction
import Cardinals.Triples.PowerEquivalence
import Cardinals.Triples.PowerFoundation
import Cardinals.Triples.PowerSets
import Cardinals.Triples.PowerQuotient
import Cardinals.Triples.PowerModel
import Cardinals.Triples.PowerNumber
import Cardinals.Triples.PowerNext
import Cardinals.Triples.PowerSerial
import Cardinals.Triples.PowerOrdinal
import Cardinals.Triples.PowerInductive
import Cardinals.Triples.PowerInfinity
import Cardinals.Triples.PowerBST
import Cardinals.Triples.PowerArithmetic
import Cardinals.Triples.PowerSeparation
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

#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Active.insert_inside
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Compositional.collect_iff
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.tower_space
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Realized.intersection
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Realized.in_collector
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Active.forces_copy
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Realized.tower_collect
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Active.forces_collector
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Realized.collectors
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.powers_of_collectors
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.PowerFragment.uniform
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.power_with_history
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.power_in_model
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.basis_available
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.World.coinduct
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.World.ext
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.World.equality
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.World.regular
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.World.powerset
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.quotient_in_model
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Seen.successor
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Realized.serial
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Realized.ordinal_step
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Realized.numerical_row
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.inductive_row
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.World.infinity
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.World.bst
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.bst_in_model
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.World.canonical
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.World.cut_on_quotient
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.arithmetic_bst_in_model
