module

public import Cardinals.Triples.ConstructInternal

/-!
# Internal proofs using a fixed finite set of standard diagonal axioms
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

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B M h D N T U X Y Z m l q z f y s I : V}

namespace Profile.Bottom.Restriction
open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection

theorem finite_readback (f : V↓[ℒₒᵣ] ⊧ F) (large : Large k)
    (U : SetTheory) (fin : Set.Finite U) (sub : U ⊆ diagonalTheory) :
    let := Theory.Presentation.ofFinite U fin
    Proof U D (application assertion n) → Reflection.Holds syntaxTests.partialTrue n := by
  let := Theory.Presentation.ofFinite U fin
  intro _ pr
  obtain ⟨v,shift⟩ := shift_budget D
  obtain ⟨N,big,_,_,T,_,_,_,_,_,_,G,K,_,_,_,model,dd,sat,ok,_,read⟩ :=
    internal_model f large D n (application assertion n+(v+1)) (fun _ _ => 0)
  have room := shift N (le_add_self.trans big)
  apply read n le_rfl (le_self_add.trans big)
  refine (sat.evaluation dd room).proof_sound U ?_ le_rfl pr 0 ok
  intro q hq _ ax I _
  obtain ⟨σ,mem,rfl⟩ := (Reflection.finite_iff U fin _).mp ax
  have names : NamesFor (restrict K.presentation (Construct.Member Construct.operations)) I ![] :=
    fun i => Fin.elim0 i
  have r := sat.read_standard σ names (by simpa using room.bound hq)
  rw [Nat.cast_zero] at r
  exact r.mpr (models_theory_iff.mp model σ (sub mem))

end Profile.Bottom.Restriction
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end

namespace Cardinals.Triples
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection
open Reflection FFL.FirstOrder.SetTheory
open Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom
open Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom.Restriction

/-- This tests derivations of the fixed applied partial-truth formula.
For a finite subtheory we do not presume all the Zermelo equivalences
to arbitrary direct translations of arithmetic sentences. -/
noncomputable def finiteDiagonalTest (U : SetTheory) (fin : Set.Finite U) : ArithmeticSentence :=
  let := Theory.Presentation.ofFinite U fin
  sentence syntaxTests (proofTest U)

theorem f_implies_finite_diagonal_test (U : SetTheory) (fin : Set.Finite U)
    (sub : U ⊆ diagonalTheory) : 𝗣𝗔 ⊢ F 🡒 finiteDiagonalTest U fin := by
  let := Theory.Presentation.ofFinite U fin
  apply Unbounded.complete
  intro V _ _ k large
  apply Semantics.Imp.models_imply.mpr
  intro f
  apply (Reflection.sentence_iff _ _).mpr
  rintro n ⟨_,_,h⟩
  obtain ⟨D,pr⟩ := (proofTest_iff U n).mp h
  exact finite_readback f large U fin sub pr

end Cardinals.Triples
