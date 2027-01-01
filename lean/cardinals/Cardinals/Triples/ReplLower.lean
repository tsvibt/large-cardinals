module

public import Cardinals.Triples.ReplValidity

/-!
# A single boundedness obligation for the unconditional ZF reflection target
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

variable {E : V → V → Prop} {S : V → V → V → Prop} {J : V}
variable {t : V}

open Cardinals.Triples.Reflection FFL.FirstOrder.SetTheory

variable {P : V → Prop}
open Profile.Matrix

theorem ArithmeticModel.good_cut (A : ArithmeticModel N s a P S) :
    Cuts (interp P 1) (Good (interp P 1)) := by
  obtain ⟨_,data,_⟩ := A.origin
  exact data.filter

/-- All the compositional and numerical structure needed below is already
available for arbitrary N and s by arithmetic_model. -/
def ImageSupply (m : V) :=
  ∃ N ≥ m, ∃ s ≥ m, ∃ a, ∃ P : V → Prop, ∃ S : V → V → V → Prop,
    ArithmeticModel N s a P S ∧ BoundedImages m (interp P 1) S

/-- Fix the source proof and the nonstandard lower bound first. Every
sufficiently large interpretation with the indicated bounds works. -/
theorem zf_reduction (big : Large k) (pr : Proof 𝗭𝗙 D (application assertion n)) :
    ∃ m, ∀ N ≥ m, ∀ s ≥ n, ∀ a (P : V → Prop) (S : V → V → V → Prop),
      ArithmeticModel N s a P S → BoundedImages m (interp P 1) S →
      Holds syntaxTests.partialTrue n := by
  obtain ⟨l,r⟩ := shift_budget D
  let b := D+application assertion n+l+k
  obtain ⟨m,bm,valid⟩ := zf_budgets b
  refine ⟨m,?_⟩
  intro N mn s small a P S A bounds
  have db : D ≤ b := le_self_add.trans (le_self_add.trans le_self_add)
  have bn := (lt_add_one _).le.trans (bm.trans mn)
  have room := r N ((add_le_add (show l ≤ b from le_add_self.trans le_self_add) le_rfl).trans
    (bm.trans mn))
  have ax := valid N mn _ _ A.model A.good_cut bounds
  have large : Large b := fun i => (big i).trans le_add_self
  have zf : A.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := A.model.standard_zf large bn ax
  have z : A.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭 :=
    Semantics.ModelsSet.of_subset zf Set.subset_union_left
  obtain ⟨L,_,wide⟩ := A.exists_along
  have traces := A.traces_of_sections wide (A.sections wide) syntaxTests.partialTrue
  have bd : application assertion n+0 ≤ N := by
    rw [add_zero]
    exact le_add_self.trans (le_self_add.trans (le_self_add.trans bn))
  exact A.transfer traces small ((A.applies assertion small bd 0).mp
    (A.model.zf_proof room ax db le_rfl pr 0 A.model.admits_zero))

theorem lower_of_images
    (h : ∀ (B : Type) [ORingStructure B] [B↓[ℒₒᵣ] ⊧* 𝗣𝗔] (k : B),
      Large k → B↓[ℒₒᵣ] ⊧ F → ∀ m : B, ImageSupply m) : 𝗣𝗔 ⊢ F 🡒 zfReflection := by
  apply Unbounded.complete
  intro B _ _ k big
  apply Semantics.Imp.models_imply.mpr
  intro f
  apply (Reflection.sentence_iff _ _).mpr
  rintro n ⟨_,_,p⟩
  obtain ⟨D,pr⟩ := (proofTest_iff 𝗭𝗙 n).mp p
  obtain ⟨m,step⟩ := zf_reduction big pr
  obtain ⟨N,bN,s,bs,a,P,S,A,b⟩ := h B k big f (n+m)
  have sub : BoundedImages m (interp P 1) S :=
    fun _ sf bd => b _ sf (bd.trans le_add_self)
  exact step N (le_add_self.trans bN) s (le_self_add.trans bs) a P S A sub

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
