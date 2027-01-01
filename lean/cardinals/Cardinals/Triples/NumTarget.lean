module

public import Cardinals.Triples.NumApplication

/-!
# From a coded proof to a numerical witness for the interpreted truth test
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

open Cardinals.Omega
open scoped Cardinals.Triples.Internal

namespace ArithmeticModel

variable [A.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭]

theorem value_mem (h : i ≤ s) : A.value i h ∈ (ω : A.system.world.Sets) := by
  rw [← A.system.omega_eq]
  exact A.in_row h

def input (i : V) (h : i ≤ s) : translation.Model A.system.world.Sets :=
  ⟨A.value i h,(dom_iff _).mpr (A.value_mem h)⟩

/-- The existential witness belongs to the interpreted omega. Hence it has
a good numerical representative, even if it exceeds every reserved input. -/
theorem named_witness (h : i ≤ s)
    (sat : A.system.world.Sets ⊧/![A.value i h] assertion) :
    ∃ y : translation.Model A.system.world.Sets, Selection.Witness (A.input i h) y ∧
      ∃ j, ∃ hj : Good (interp P 1) j, Tagged P j ∧ A.system.world.obj j hj = y.val := by
  have t := DirectTranslation.Model.evalb_singleton_translate_iff
    (π := translation) (φ := syntaxTests.partialTrue.val) (x := A.input i h)
  rw [Triples.Internal.same] at t
  have hit : Holds syntaxTests.partialTrue (A.input i h) := t.mp sat
  obtain ⟨y,ok⟩ := (Selection.witness_iff _).mp hit
  exact ⟨y,ok,(A.system.omega_iff y.val).mp ((dom_iff _).mp y.dom)⟩

end ArithmeticModel

/-- All standard Z axioms and the particular proof, even when its input
and proof code are nonstandard, on the same interpreted domain. -/
theorem interpreted_witness (f : V↓[ℒₒᵣ] ⊧ F) (pr : Proof 𝗭 D (application assertion n))
    (small : n ≤ s) (k : V) (big : ∀ j : ℕ, (j : V) ≤ k) :
    ∃ N ≥ k, ∃ a, ∃ P : V → Prop, ∃ S : V → V → V → Prop,
      ∃ A : ArithmeticModel N s a P S, ∃ _ : A.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭,
        ∃ y : translation.Model A.system.world.Sets, Selection.Witness (A.input n small) y ∧
          ∃ j, ∃ hj : Good (interp P 1) j, Tagged P j ∧ A.system.world.obj j hj = y.val := by
  obtain ⟨N,b,a,P,S,A,ax,sat⟩ := fixed_application f assertion pr small k
  let : A.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭 := by
    refine models_theory_iff.mpr fun φ hp => ax φ hp ?_
    rw [Sentence.quote_eq_encode]
    exact big _
  exact ⟨N,b,a,P,S,A,inferInstance,A.named_witness small sat⟩

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
