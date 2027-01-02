module

import Cardinals.Deletion.Sharp
import Cardinals.Deletion.Components
meta import Lean

open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, _) in env.constants do
    unless (`Cardinals.Deletion).isPrefixOf name do continue
    let ax ← collectAxioms name
    for a in ax do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "{name} depends on unexpected axiom {a}"
    count := count + 1
  if count == 0 then throwError "no Deletion declarations found"
  logInfo m!"Checked axiom dependencies for {count} declarations in Cardinals.Deletion."

open Cardinals.Deletion

#print axioms infinite_to_D
#print axioms D_iff_finite
#print axioms System.Laws.triple
#print axioms System.Laws.domains
#print axioms System.prune
#print axioms System.apart_iff
#print axioms System.prune_components
#print axioms System.unique_iff
#print axioms System.Unique.root_iff_min
#print axioms Family.Trace.good
#print axioms Family.Valid.transport_c
#print axioms Family.Valid.transport_d
#print axioms Family.Valid.transport_depth
#print axioms Family.Valid.laws
#print axioms Family.Valid.invariant
#print axioms Family.extract
#print axioms Family.Chain.enumerate
#print axioms Family.Chain.supply
#print axioms Family.Chain.prune
#print axioms Family.finiteReduction
#print axioms D_to_weakChain
#print axioms weakChain_to_UNF
#print axioms D_to_strong
#print axioms D_to_UNF
#print axioms infinite_to_UNF
#print axioms Example.valid
#print axioms Example.rounds
#print axioms Example.twoRoots
#print axioms Family.growth
#print axioms Family.twoRounds_iff
