module

import Cardinals.Triples.UniformOmegaReduction
import Cardinals.Triples.UniformOmegaSlots
import Cardinals.Triples.UniformOmegaCalc
import Cardinals.Triples.UniformOmegaArithmetic
import Cardinals.Triples.UniformOmegaTrace
import Cardinals.Triples.UniformOmegaCodes
import Cardinals.Triples.UniformOmegaPair
import Cardinals.Triples.UniformOmegaApply
import Cardinals.Triples.UniformOmegaEval
import Cardinals.Triples.UniformOmegaLaw
import Cardinals.Triples.UniformOmegaCombine
import Cardinals.Triples.UniformOmegaInduction
import Cardinals.Triples.UniformOmegaSat
import Cardinals.Triples.UniformOmegaAtoms
import Cardinals.Triples.UniformOmegaDual
import Cardinals.Triples.UniformOmegaValid
import Cardinals.Triples.UniformOmegaBoolean
import Cardinals.Triples.UniformOmegaQF
import Cardinals.Triples.UniformOmegaComparison
import Cardinals.Triples.UniformOmegaResidual
import Cardinals.Triples.UniformOmegaFormation
import Cardinals.Triples.UniformOmegaShifted
import Cardinals.Triples.UniformOmegaBounded
import Cardinals.Triples.UniformOmegaBinders
import Cardinals.Triples.UniformOmegaExtend
import Cardinals.Triples.UniformOmegaRoots
import Cardinals.Triples.UniformOmegaSubst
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
#print axioms Cardinals.Triples.UniformOmega.slots_typed
#print axioms Cardinals.Triples.UniformOmega.term_binary
#print axioms Cardinals.Triples.UniformOmega.direct_defined
#print axioms Cardinals.Triples.UniformOmega.direct_typed
#print axioms Cardinals.Triples.UniformOmega.direct_closed
#print axioms Cardinals.Triples.UniformOmega.under_comp
#print axioms Cardinals.Triples.UniformOmega.under_ball
#print axioms Cardinals.Triples.UniformOmega.under_bex
#print axioms Cardinals.Triples.UniformOmega.direct_quote
#print axioms Cardinals.Triples.UniformOmega.compiler_total
#print axioms Cardinals.Triples.UniformOmega.guarded_matrix
#print axioms Cardinals.Triples.UniformOmega.quoted_comparison
#print axioms Cardinals.Triples.UniformOmega.diagonal_iff
#print axioms Cardinals.Triples.UniformOmega.advance
#print axioms Cardinals.Triples.UniformOmega.number_provable
#print axioms Cardinals.Triples.UniformOmega.number_functional
#print axioms Cardinals.Triples.UniformOmega.application_open
#print axioms Cardinals.Triples.UniformOmega.tests_open
#print axioms Cardinals.Triples.UniformOmega.matrix_imp_at
#print axioms Cardinals.Triples.UniformOmega.forward_reduction
#print axioms Cardinals.Triples.UniformOmega.diagonal_forward
#print axioms Cardinals.Triples.UniformOmega.application_under
#print axioms Cardinals.Triples.UniformOmega.matrix_imp_exact
#print axioms Cardinals.Triples.UniformOmega.matrix_imp_quote
#print axioms Cardinals.Triples.UniformOmega.direct_neg
#print axioms Cardinals.Triples.UniformOmega.direct_imp
#print axioms Cardinals.Triples.UniformOmega.under_neg
#print axioms Cardinals.Triples.UniformOmega.under_and
#print axioms Cardinals.Triples.UniformOmega.under_or
#print axioms Cardinals.Triples.UniformOmega.numAt_mem
#print axioms Cardinals.Triples.UniformOmega.numAt_unique
#print axioms Cardinals.Triples.UniformOmega.withNumber
#print axioms Cardinals.Triples.UniformOmega.withPred
#print axioms Cardinals.Triples.UniformOmega.Computes.use
#print axioms Cardinals.Triples.UniformOmega.computes_add
#print axioms Cardinals.Triples.UniformOmega.computes_mul
#print axioms Cardinals.Triples.UniformOmega.Cert.join
#print axioms Cardinals.Triples.UniformOmega.produces_pair
#print axioms Cardinals.Triples.UniformOmega.produces_func
#print axioms Cardinals.Triples.UniformOmega.produces_rel
#print axioms Cardinals.Triples.UniformOmega.produces_nrel
#print axioms Cardinals.Triples.UniformOmega.produces_ex
#print axioms Cardinals.Triples.UniformOmega.call_congr
#print axioms Cardinals.Triples.UniformOmega.termCall_val
#print axioms Cardinals.Triples.UniformOmega.atomCall_val
#print axioms Cardinals.Triples.UniformOmega.Agrees.use
#print axioms Cardinals.Triples.UniformOmega.Agrees.replace
#print axioms Cardinals.Triples.UniformOmega.law_proof
#print axioms Cardinals.Triples.UniformOmega.combine
#print axioms Cardinals.Triples.UniformOmega.compiled_agrees
#print axioms Cardinals.Triples.UniformOmega.exit_internal
#print axioms Cardinals.Triples.UniformOmega.matrix_of_tracks
#print axioms Cardinals.Triples.UniformOmega.tracks_rel
#print axioms Cardinals.Triples.UniformOmega.matrix_imp_rel
#print axioms Cardinals.Triples.UniformOmega.tracks_nrel
#print axioms Cardinals.Triples.UniformOmega.matrix_imp_nrel
#print axioms Cardinals.Triples.UniformOmega.checks_node
#print axioms Cardinals.Triples.UniformOmega.matches_and
#print axioms Cardinals.Triples.UniformOmega.matches_or
#print axioms Cardinals.Triples.UniformOmega.MatchesAt.tracks
#print axioms Cardinals.Triples.UniformOmega.qf_induction
#print axioms Cardinals.Triples.UniformOmega.matrix_imp_qf
#print axioms Cardinals.Triples.UniformOmega.qf_matrix
#print axioms Cardinals.Triples.UniformOmega.qf_forward
#print axioms Cardinals.Triples.UniformOmega.forward_residual
#print axioms Cardinals.Triples.UniformOmega.check_mix
#print axioms Cardinals.Triples.UniformOmega.checks_shifted
#print axioms Cardinals.Triples.UniformOmega.produces_ball
#print axioms Cardinals.Triples.UniformOmega.produces_bex
#print axioms Cardinals.Triples.UniformOmega.checks_ball
#print axioms Cardinals.Triples.UniformOmega.checks_bex
#print axioms Cardinals.Triples.UniformOmega.checks_bounded
#print axioms Cardinals.Triples.UniformOmega.matches_of_roots
#print axioms Cardinals.Triples.UniformOmega.matrix_imp_of_roots
#print axioms Cardinals.Triples.UniformOmega.forward_of_roots
#print axioms Cardinals.Triples.UniformOmega.bounded_all
#print axioms Cardinals.Triples.UniformOmega.bounded_ex
#print axioms Cardinals.Triples.UniformOmega.extend_all
#print axioms Cardinals.Triples.UniformOmega.extend_ex
#print axioms Cardinals.Triples.UniformOmega.TwoSlots.all
#print axioms Cardinals.Triples.UniformOmega.TwoSlots.ex
#print axioms Cardinals.Triples.UniformOmega.matches_all
#print axioms Cardinals.Triples.UniformOmega.matches_ex
#print axioms Cardinals.Triples.UniformOmega.matrix_imp_of_two
#print axioms Cardinals.Triples.UniformOmega.forward_of_two
