module

import Cardinals.Triples.OnePairCode
import Cardinals.Triples.OnePairCut
import Cardinals.Triples.OnePairOrder
import Cardinals.Triples.OnePairSelection
import Cardinals.Triples.OnePairRegions
import Cardinals.Triples.OnePairCells
import Cardinals.Triples.OnePairLink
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

#print axioms Cardinals.Triples.Code.Internal.OnePair.Read.increase
#print axioms Cardinals.Triples.Code.Internal.OnePair.Read.enlarge
#print axioms Cardinals.Triples.Code.Internal.OnePair.Read.image
#print axioms Cardinals.Triples.Code.Internal.OnePair.Read.rollback_source
#print axioms Cardinals.Triples.Code.Internal.OnePair.allSlots_rollback
#print axioms Cardinals.Triples.Code.Internal.OnePair.allSlots_arith
#print axioms Cardinals.Triples.Code.Internal.OnePair.read_arith
#print axioms Cardinals.Triples.Code.Internal.OnePair.forward
#print axioms Cardinals.Triples.Code.Internal.OnePair.backward
#print axioms Cardinals.Triples.Code.Internal.OnePair.Query.identity
#print axioms Cardinals.Triples.Code.Internal.OnePair.Query.first
#print axioms Cardinals.Triples.Code.Internal.OnePair.Query.second
#print axioms Cardinals.Triples.Selection.Bounded.Store.PhysicalCell.Reading.ofQuery
#print axioms Cardinals.Triples.Code.Internal.OnePair.cut_clash
#print axioms Cardinals.Triples.OneColumn.strict_seed
#print axioms Cardinals.Triples.Selection.Bounded.Store.PhysicalCell.strict_cells
#print axioms Cardinals.Triples.Selection.Rows.Region.Inclusion.collection
#print axioms Cardinals.Triples.Selection.Bounded.Store.Rise.Segment.ranges_of_region
#print axioms Cardinals.Triples.Code.Internal.OnePair.Stored.grow
#print axioms Cardinals.Triples.Code.Internal.OnePair.Stored.image
#print axioms Cardinals.Triples.Code.Internal.OnePair.Stored.conflict
#print axioms Cardinals.Triples.Code.Internal.OnePair.rawBit_arith
#print axioms Cardinals.Triples.Code.Internal.OnePair.Header.bit
#print axioms Cardinals.Triples.Code.Internal.OnePair.first_filter
#print axioms Cardinals.Triples.Code.Internal.OnePair.second_filter
#print axioms Cardinals.Triples.Code.Internal.OnePair.commands
#print axioms Cardinals.Triples.Code.Internal.OnePair.Rule.costs
#print axioms Cardinals.Triples.Code.Internal.OnePair.install
