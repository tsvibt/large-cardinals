module

import Cardinals.FourthMark.DifferenceBounds
import Cardinals.FourthMark.DifferenceGame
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

#print axioms Cardinals.FourthMark.Plan.read_stream
#print axioms Cardinals.FourthMark.PrefixTests.Branch.decode_encode
#print axioms Cardinals.FourthMark.PrefixTests.certificate_closed
#print axioms Cardinals.FourthMark.PrefixTests.certificate_iff
#print axioms Cardinals.FourthMark.PrefixTests.appears_analytic
#print axioms Cardinals.FourthMark.DST.closed_iff
#print axioms Cardinals.FourthMark.DST.analytic_iff
#print axioms Cardinals.FourthMark.DST.analytic_union
#print axioms Cardinals.FourthMark.DST.index_wellFounded
#print axioms Cardinals.FourthMark.DST.index_type
#print axioms Cardinals.FourthMark.DST.stage_type
#print axioms Cardinals.FourthMark.DST.oddStage_iff
#print axioms Cardinals.FourthMark.Quad.gapIso
#print axioms Cardinals.FourthMark.Quad.legal
#print axioms Cardinals.FourthMark.Quad.enumerate
#print axioms Cardinals.FourthMark.Quad.priority_iff
#print axioms Cardinals.FourthMark.DST.Difference
#print axioms Cardinals.FourthMark.DST.delay_le
#print axioms Cardinals.FourthMark.DST.tests_coanalytic
#print axioms Cardinals.FourthMark.DST.tests_decreasing
#print axioms Cardinals.FourthMark.DST.accept_hit
#print axioms Cardinals.FourthMark.DST.accept_miss
#print axioms Cardinals.FourthMark.DST.difference_of_scan
#print axioms Cardinals.FourthMark.PrefixTests.first_iff
#print axioms Cardinals.FourthMark.PrefixTests.even_difference
#print axioms Cardinals.FourthMark.PrefixTests.complement_difference
#print axioms Cardinals.FourthMark.PrefixTests.determined_of_ambiguous
#print axioms Cardinals.FourthMark.A4_of_header_games
#print axioms Cardinals.FourthMark.A4_of_ambiguous_determinacy
#print axioms Cardinals.FourthMark.A4_of_difference_determinacy
#print axioms Cardinals.FourthMark.Arena.payoff_difference
#print axioms Cardinals.FourthMark.Arena.determined_of_ambiguous
#print axioms Cardinals.FourthMark.uniform_height_of_ambiguous
