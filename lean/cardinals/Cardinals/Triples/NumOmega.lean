module

public import Cardinals.Triples.NumLeast
public import Cardinals.Triples.SepProof

/-!
# The quotient's omega is exactly the good numerical row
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

variable {P : V → Prop} {M : V}

open FFL.FirstOrder.SetTheory

theorem closed_iff {α : Type*} [SetStructure α] [Nonempty α] [α↓[ℒₛₑₜ] ⊧* 𝗭]
    (I : α) : Closed I ↔ IsInductive I := by
  constructor
  · intro h
    exact ⟨h.1 _ (by simp),fun u hu => h.2 u hu _ (fun _ => mem_succ_iff)⟩
  intro h
  refine ⟨fun e he => ?_,fun u hu v hv => ?_⟩
  · rw [isEmpty_iff_eq_empty.mp he]
    exact h.zero
  have eq : v = SetTheory.succ u := mem_ext_iff.mpr fun z => (hv z).trans mem_succ_iff.symm
  rw [eq]
  exact h.succ hu

namespace System

variable (A : System P a) [A.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭]

theorem omega_eq : A.naturals = (ω : A.world.Sets) := by
  apply (A.world.extensionality _ _).mpr
  intro u
  exact ⟨fun hu => A.least_closed _ ((closed_iff _).mpr ω_isInductive) u hu,
    fun hu => ((closed_iff _).mp A.closed).ω_subset u hu⟩

theorem omega_iff (u : A.world.Sets) :
    u ∈ (ω : A.world.Sets) ↔
    ∃ i, ∃ hi : Good (interp P 1) i, Tagged P i ∧ A.world.obj i hi = u := by
  rw [← A.omega_eq,A.represented]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i,_,((A.row i).mp hi).1,rfl⟩
  rintro ⟨i,hi,ni,rfl⟩
  exact ⟨i,(A.row i).mpr ⟨ni,hi⟩,rfl⟩

end System

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
