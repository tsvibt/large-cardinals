module

public import Cardinals.Triples.NumReadback

/-!
# Reducing reflection for Z to representation of numerical traces
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

namespace Profile.Bottom

variable {P : V → Prop} {M : V} {S : V → V → V → Prop}
open FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection
variable (A : ArithmeticModel N s a P S)

/-- One common lower bound on the formula budget and the input reserve.
No test on the proof or its conclusion is part of this requirement. -/
def Supply (m : V) :=
  ∃ N ≥ m, ∃ s ≥ m, ∃ a, ∃ P : V → Prop, ∃ S : V → V → V → Prop,
    ∃ A : ArithmeticModel N s a P S, ∃ _ : A.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭,
      A.Traces syntaxTests.partialTrue

/-- Unconditionally, all of Supply except the two trace conditions. -/
theorem supply_base (f : V↓[ℒₒᵣ] ⊧ F) (big : Large k) (m : V) :
    ∃ N ≥ m, ∃ s ≥ m, ∃ a, ∃ P : V → Prop, ∃ S : V → V → V → Prop,
      ∃ A : ArithmeticModel N s a P S, ∃ _ : A.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭,
        ∃ L : Filter (Page V), L.NeBot ∧ ArithmeticModel.Along P s L := by
  obtain ⟨N,b,a,P,S,A,ax,_⟩ := arithmetic_sound f 0 (k+m) m
  refine ⟨N,le_add_self.trans ((lt_add_one _).le.trans b),m,le_rfl,a,P,S,A,?_,A.exists_along⟩
  refine models_theory_iff.mpr fun φ hp => ax φ hp ?_
  rw [Sentence.quote_eq_encode]
  exact (big _).trans le_self_add

theorem truth_of_supply (all : ∀ m : V, Supply m)
    (pr : Proof 𝗭 D (application assertion n)) : Holds syntaxTests.partialTrue n := by
  obtain ⟨l,r⟩ := Matrix.shift_budget D
  let b := D+application assertion n+l
  obtain ⟨u,hu,B⟩ := Matrix.budgets b
  obtain ⟨N,bN,s,bs,a,P,S,A,_,traces⟩ := all (n+u)
  have un : u ≤ N := le_add_self.trans bN
  have bn : b ≤ N := (lt_add_one _).le.trans (hu.trans un)
  have room := r N ((add_le_add le_add_self le_rfl).trans (hu.trans un))
  have ax (p : V) (hp : p < D) (sp : p ∈ (𝗦𝗘𝗣).axiomClass) : ∀ I, S p 0 I := by
    have pb : p ≤ b := hp.le.trans (le_self_add.trans le_self_add)
    obtain ⟨t,⟨sf,cl⟩,u₁,u₂⟩ := B _ pb sp
    exact A.model.truth.close cl (by rw [add_zero]; exact pb.trans bn) (u₂.trans un)
      (A.model.body sf (u₁.trans un) (u₂.trans un))
  have small : n ≤ s := le_self_add.trans bs
  have bd : application assertion n + 0 ≤ N := by
    rw [add_zero]
    exact le_add_self.trans (le_self_add.trans bn)
  exact A.transfer traces small ((A.applies assertion small bd 0).mp
    (A.model.proof room ax le_rfl pr 0 A.model.admits_zero))

/-- The remaining premise only asks for sets coding unary predicates
along a common family of arbitrarily wide numerical trials. -/
theorem lower_of_traces
    (traces : ∀ (B : Type) [ORingStructure B] [B↓[ℒₒᵣ] ⊧* 𝗣𝗔] (k : B),
      Large k → B↓[ℒₒᵣ] ⊧ F → ∀ m : B, Supply m) : 𝗣𝗔 ⊢ F 🡒 zReflection := by
  apply Unbounded.complete
  intro B _ _ k big
  apply Semantics.Imp.models_imply.mpr
  intro f
  apply (Reflection.sentence_iff _ _).mpr
  rintro n ⟨_,_,p⟩
  obtain ⟨D,pr⟩ := (proofTest_iff 𝗭 n).mp p
  exact truth_of_supply (traces B k big f) pr

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
