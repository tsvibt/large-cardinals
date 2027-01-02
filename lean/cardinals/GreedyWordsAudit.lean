module

import Cardinals.GreedyWords.Size
import Cardinals.GreedyWords.ListScan
meta import Lean

open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, _) in env.constants do
    unless (`Cardinals.GreedyWords).isPrefixOf name do continue
    let ax ← collectAxioms name
    for a in ax do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "{name} depends on unexpected axiom {a}"
    count := count + 1
  if count == 0 then throwError "no project declarations found"
  logInfo m!"Checked axiom dependencies for {count} declarations in Cardinals.GreedyWords."

open Cardinals.GreedyWords
#print axioms Scan.step
#print axioms Scan.first_iff
#print axioms Scan.kept_iff
#print axioms Scan.restrict
#print axioms wordWF
#print axioms Laws.cut
#print axioms Test.read_cut
#print axioms Test.hit_cut
#print axioms Test.restrict
#print axioms Jump.transfer
#print axioms Run.extract
#print axioms card_grow
#print axioms thin_card
#print axioms Run.thin
#print axioms Run.bounded
#print axioms thinning
#print axioms Supply.run
#print axioms from_prefixes
#print axioms Room.permanent
#print axioms Room.laws
#print axioms Room.rich
#print axioms fixed_front
#print axioms Embeddings.supply
#print axioms Embeddings.bounded
#print axioms upper
#print axioms upper_two
#print axioms Scan.transport
#print axioms Test.lift_hit
#print axioms Witness.number
#print axioms numbered_iff
#print axioms Embeddings.numbered
#print axioms finite_upper
#print axioms finite_upper_two
#print axioms Scan.sorted_visit
#print axioms Test.equalPresent_iff
#print axioms Test.scan_eq_visit
#print axioms Coding.word
#print axioms SequenceEmbeddings.expand
#print axioms Sizes.room
#print axioms SequenceEmbeddings.numbered
#print axioms gw_of_sequences
#print axioms gw_two_of_sequences
#print axioms gw_all_of_sequences
