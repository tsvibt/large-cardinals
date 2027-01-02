module

import Cardinals.ExpressionColors.Reduction
import Cardinals.ExpressionColors.Estimate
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

#print axioms Cardinals.ExpressionColors.Rules.top_same
#print axioms Cardinals.ExpressionColors.Rules.generated
#print axioms Cardinals.ExpressionColors.Ranked.Domain.drop
#print axioms Cardinals.ExpressionColors.Ranked.Domain.Path.length_le
#print axioms Cardinals.ExpressionColors.Ranked.Domain.Generates.distinct_bound
#print axioms Cardinals.ExpressionColors.Ranked.finite_table
#print axioms Cardinals.ExpressionColors.Rules.extract
#print axioms Cardinals.ExpressionColors.card_quad
#print axioms Cardinals.ExpressionColors.fc_iff_tests
#print axioms Cardinals.ExpressionColors.stages_iff_global
#print axioms Cardinals.ExpressionColors.bounded_reduction
#print axioms Cardinals.ExpressionColors.bounded_small
#print axioms Cardinals.ExpressionColors.FC.toF
#print axioms Cardinals.ExpressionColors.FC.small
#print axioms Cardinals.ExpressionColors.Ranking.top
#print axioms Cardinals.ExpressionColors.F.global
#print axioms Cardinals.ExpressionColors.F.toFC
#print axioms Cardinals.ExpressionColors.fc_iff_f
#print axioms Cardinals.ExpressionColors.finite_cutoff
#print axioms Cardinals.ExpressionColors.closed_bound
