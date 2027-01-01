module

import Cardinals.Triples.ReplLower
import Cardinals.Triples.SelectSchemeModel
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

open Cardinals Cardinals.Triples FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection
open Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom

open Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (f : V↓[ℒₒᵣ] ⊧ F) (k s : V) :
    ∃ N ≥ k+1, ∃ a, ∃ P : V → Prop, ∃ G : V → V → V → Prop,
      ArithmeticModel N s a P G ∧ Regions P s (s+1) (s+1+1) ∧
      AgreesBelow N P (s+1) (s+1+1) ∧ BoundedWitnesses k P (s+1) :=
  model_with_bounds f k s

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (f : V↓[ℒₒᵣ] ⊧ F) (k s : V) :
    ∃ N ≥ k+1, ∃ a, ∃ P : V → Prop, ∃ G : V → V → V → Prop,
      ArithmeticModel N s a P G ∧ Regions P s (s+1) (s+1+1) ∧
      AgreesBelow N P (s+1) (s+1+1) ∧ RangeRows P (s+1) ∧ RawCollection k P (s+1) :=
  model_with_collection f k s

#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.anchored_iff
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.cut_comparison
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.AgreesBelow.reflect_bound
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.AgreesBelow.bounded
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom.model_with_bounds
#print axioms Cardinals.Triples.f_implies_z_reflection
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Window.install_between
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Realized.temporary_range
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Realized.range_rows
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom.model_with_collection

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (f : V↓[ℒₒᵣ] ⊧ F) (k s : V) :
    ∃ N ≥ k+1, ∃ a, ∃ P : V → Prop, ∃ G : V → V → V → Prop,
      ArithmeticModel N s a P G ∧ Regions P s (s+1) (s+1+1) ∧
      Profile.Matrix.LocalImages k P (s+1) G := model_with_local_images f k s

#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom.model_with_local_images

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (f : V↓[ℒₒᵣ] ⊧ F) (k s : V) :
    ∃ N ≥ k+1, ∃ b, ∃ P : V → Prop, ∃ G : V → V → V → Prop,
      ArithmeticModel N s b P G ∧ AgreesBelow N P (s+1) (s+1+1) ∧
      RawCollection k P (s+1) ∧ Profile.Matrix.OldImages k P (s+1) G ∧
      ∃ K : Interior P s (s+1) (s+1+1) b, K.Sets↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧 :=
  model_with_interior f k s

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (f : V↓[ℒₒᵣ] ⊧ F) (k s : V) :
    ∃ N ≥ k+1, ∃ b, ∃ P : V → Prop, ∃ G : V → V → V → Prop,
      ArithmeticModel N s b P G ∧ AgreesBelow N P (s+1) (s+1+1) ∧
      Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Separation k P ∧
      StrongCollection k P (s+1) ∧ ∃ K : Interior P s (s+1) (s+1+1) b,
        K.Sets↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧 ∧ K.Separates k ∧ K.Collects k ∧ K.Replaces k :=
  model_with_schemes f k s

#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.WireData.collectors
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.OldCollectors.separation
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom.Interior.full_power
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom.Interior.bst
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom.model_with_interior
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.WireData.strong_collection
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom.Interior.collect
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom.Interior.replacement
#print axioms Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom.model_with_schemes
