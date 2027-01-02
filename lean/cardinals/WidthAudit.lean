module

import Cardinals.Triples.UniformWidthVector
import Cardinals.Triples.UniformWidthFrame
import Cardinals.Triples.UniformWidthSubst
import Cardinals.Triples.UniformWidthCalls
import Cardinals.Triples.UniformWidthLaw
import Cardinals.Triples.UniformWidthTruth
import Cardinals.Triples.UniformWidthInvariant
import Cardinals.Triples.UniformWidthDef
import Cardinals.Triples.UniformWidthLeaves
import Cardinals.Triples.UniformWidthTerms
import Cardinals.Triples.UniformWidthAtoms
import Cardinals.Triples.UniformWidthBoolean
import Cardinals.Triples.UniformWidthBind
import Cardinals.Triples.UniformWidthInduction
import Cardinals.Triples.UniformWidthForward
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
#print axioms Cardinals.Triples.UniformWidth.withCons
#print axioms Cardinals.Triples.UniformWidth.head_read
#print axioms Cardinals.Triples.UniformWidth.tail_read
#print axioms Cardinals.Triples.UniformWidth.read_succ
#print axioms Cardinals.Triples.UniformWidth.Frame.shift
#print axioms Cardinals.Triples.UniformWidth.Frame.cons
#print axioms Cardinals.Triples.UniformWidth.Vars.opening
#print axioms Cardinals.Triples.UniformWidth.shift_hole
#print axioms Cardinals.Triples.UniformWidth.binary_open
#print axioms Cardinals.Triples.UniformWidth.relation_open
#print axioms Cardinals.Triples.UniformWidth.frame_iff
#print axioms Cardinals.Triples.UniformWidth.term_def
#print axioms Cardinals.Triples.UniformWidth.formula_def
#print axioms Cardinals.Triples.UniformWidth.variable_good
#print axioms Cardinals.Triples.UniformWidth.compare_call
#print axioms Cardinals.Triples.UniformWidth.all_terms
#print axioms Cardinals.Triples.UniformWidth.good_rel
#print axioms Cardinals.Triples.UniformWidth.good_nrel
#print axioms Cardinals.Triples.UniformWidth.good_and
#print axioms Cardinals.Triples.UniformWidth.good_or
#print axioms Cardinals.Triples.UniformWidth.under_cons
#print axioms Cardinals.Triples.UniformWidth.lift_all
#print axioms Cardinals.Triples.UniformWidth.lift_ex
#print axioms Cardinals.Triples.UniformWidth.good_all
#print axioms Cardinals.Triples.UniformWidth.good_ex
#print axioms Cardinals.Triples.UniformWidth.all_formulas
#print axioms Cardinals.Triples.UniformWidth.two_slots
#print axioms Cardinals.Triples.UniformWidth.width_two
#print axioms Cardinals.Triples.UniformWidth.forward
