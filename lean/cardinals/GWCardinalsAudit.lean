module

import Cardinals.GreedyWords.Vopenka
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
#print axioms sizes_Iio
#print axioms Cuts.lower_lt
#print axioms Cuts.color_eq_iff
#print axioms Cuts.layout
#print axioms Cuts.sizes
#print axioms Rank.Extendibility
#print axioms Rank.empty_iff
#print axioms Rank.doubleton_iff
#print axioms Rank.Acts.ordered
#print axioms Rank.Reads.split
#print axioms Rank.Extendibility.cofinal
#print axioms Rank.room
#print axioms Rank.code_injective
#print axioms Rank.acts_code
#print axioms Rank.read_code
#print axioms Rank.restrict
#print axioms Cuts.sequences
#print axioms Cuts.numbered
#print axioms Cuts.gw
#print axioms gw_of_rank
#print axioms gw_all_of_rank
#print axioms Rigidity.stationary
#print axioms Rigidity.coloring
#print axioms Rigidity.rigid_of_coloring
#print axioms Rigidity.successor
#print axioms Caps.exists_caps
#print axioms Vopenka
#print axioms Family.countable
#print axioms Family.get
#print axioms Family.Action.critical
#print axioms Family.Action.jump
#print axioms Family.Action.restrict
#print axioms Vopenka.extendibility
#print axioms gw_of_bridge
#print axioms gw_of_vopenka
#print axioms numbered_of_vopenka
#print axioms gw_all_of_vopenka
