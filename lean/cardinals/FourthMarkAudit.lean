module

import Cardinals.FourthMark.Statement
import Cardinals.FourthMark.Partition
import Cardinals.FourthMark.Search
import Cardinals.FourthMark.Strategy
import Cardinals.FourthMark.Reduction
import Cardinals.FourthMark.Common
import Cardinals.FourthMark.Simultaneous
import Cardinals.FourthMark.Projection
import Cardinals.FourthMark.Answers
import Cardinals.FourthMark.Policy
import Cardinals.FourthMark.Selection
import Cardinals.FourthMark.Game
import Cardinals.FourthMark.Example
import Cardinals.FourthMark.Header
import Cardinals.FourthMark.HeaderGame
meta import Lean

open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, _) in env.constants do
    unless (`Cardinals.FourthMark).isPrefixOf name do continue
    let ax ← collectAxioms name
    for a in ax do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "{name} depends on unexpected axiom {a}"
    count := count + 1
  if count == 0 then throwError "no project declarations found"
  logInfo m!"Checked axiom dependencies for {count} declarations in Cardinals.FourthMark."

#print axioms Cardinals.FourthMark.A4
#print axioms Cardinals.FourthMark.assemble_bijective
#print axioms Cardinals.FourthMark.partition
#print axioms Cardinals.FourthMark.drops
#print axioms Cardinals.FourthMark.batch
#print axioms Cardinals.FourthMark.rounds
#print axioms Cardinals.FourthMark.adaptive
#print axioms Cardinals.FourthMark.Strategy.count
#print axioms Cardinals.FourthMark.Strategy.parity
#print axioms Cardinals.FourthMark.Rich.on_rows
#print axioms Cardinals.FourthMark.Rich.tree
#print axioms Cardinals.FourthMark.Hit.success
#print axioms Cardinals.FourthMark.finite_reduction
#print axioms Cardinals.FourthMark.Series.Stable.step
#print axioms Cardinals.FourthMark.Series.run
#print axioms Cardinals.FourthMark.Series.simultaneous
#print axioms Cardinals.FourthMark.Hit.pass
#print axioms Cardinals.FourthMark.Series.simultaneous_at
#print axioms Cardinals.FourthMark.Series.Valid.fiber
#print axioms Cardinals.FourthMark.Series.Fiber.represent
#print axioms Cardinals.FourthMark.Series.Fiber.stabilize
#print axioms Cardinals.FourthMark.Series.stop_reply
#print axioms Cardinals.FourthMark.Series.Selected.reply
#print axioms Cardinals.FourthMark.Series.policy_of_favorable
#print axioms Cardinals.FourthMark.Series.success_of_favorable
#print axioms Cardinals.FourthMark.Series.greedy_mem
#print axioms Cardinals.FourthMark.Series.greedy_dominates
#print axioms Cardinals.FourthMark.Series.greedy_grows
#print axioms Cardinals.FourthMark.Series.fourth_exists
#print axioms Cardinals.FourthMark.Arena.compatible_limit
#print axioms Cardinals.FourthMark.Arena.favorable
#print axioms Cardinals.FourthMark.Arena.common_of_determined
#print axioms Cardinals.FourthMark.A4_of_determinacy
#print axioms Cardinals.FourthMark.rich_all
#print axioms Cardinals.FourthMark.Example.local_separation
#print axioms Cardinals.FourthMark.LexLE.antisymm
#print axioms Cardinals.FourthMark.Series.Fiber.header
#print axioms Cardinals.FourthMark.Series.Fiber.header_le
#print axioms Cardinals.FourthMark.Arena.payoff_iff
#print axioms Cardinals.FourthMark.A4_of_header_games
