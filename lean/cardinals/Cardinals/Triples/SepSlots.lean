module

public import Cardinals.Triples.PowerSeparation

/-!
# Arithmetic choices of terms in the combined address array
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

namespace Profile.Matrix



open Classical in
def termAt (n i : V) := if i < n then qqBvar i else qqFvar (i-n)

theorem term_ok (n i : V) : IsSemiterm ℒₛₑₜ n (termAt n i) ∧ position n (termAt n i) = i := by
  by_cases h : i < n
  · simp [termAt,h,bound_position]
  rw [termAt,ite_eq_right h,free_position,tsub_add_cancel_of_le (le_of_not_gt h)]
  exact ⟨by simp,rfl⟩

instance termAt_def : ℒₒᵣ-function₂[V] termAt := by
  have : ℒₒᵣ-function₂[V] (· - ·) := FFL.FirstOrder.Defined.to_definable ⟨sub_defined.df⟩
  have ar : ℒₒᵣ-relation₃[V] (fun x n i =>
      (i < n ∧ x = qqBvar i) ∨ (¬i < n ∧ x = qqFvar (i-n))) := by
    unfold qqBvar qqFvar
    definability
  refine ar.of_iff fun v => ?_
  change v 0 = termAt (v 1) (v 2) ↔ _
  by_cases h : v 2 < v 1 <;> simp [termAt,h]

def edgeCode (n i j : V) : V := qqRel 2 1 ?[termAt n i,termAt n j]

instance edgeCode_def : ℒₒᵣ-function₃[V] edgeCode := by
  have : ℒₒᵣ-function₃[V] qqRel := FFL.FirstOrder.Defined.to_definable ⟨qqRel_defined.df⟩
  have : ℒₒᵣ-function₂[V] adjoin := FFL.FirstOrder.Defined.to_definable ⟨adjoin_defined.df⟩
  unfold edgeCode
  apply DefinableFunction₃.comp (F := qqRel)
  · infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := adjoin)
  · apply DefinableFunction₂.comp (F := termAt) <;> infer_instance
  apply DefinableFunction₂.comp (F := adjoin)
  · apply DefinableFunction₂.comp (F := termAt) <;> infer_instance
  infer_instance

/-- A single code, with no extra budget needed for the proof of its meaning. -/
def Reads (n c : V) (Q : (V → V → Prop) → V → Prop) :=
  IsSemiformula ℒₛₑₜ n c ∧
    ∀ (M : V) (P : V → Prop), Compositional M P → c+n ≤ M → ∀ I,
      P ⟪c,n,I⟫ ↔ Q (interp P 1) I

theorem read_edge (n i j : V) :
    Reads n (edgeCode n i j) (fun E I => E (zget I i) (zget I j)) := by
  have hu := term_ok n i
  have hv := term_ok n j
  have vec : IsSemitermVec ℒₛₑₜ (2 : V) n ?[termAt n i,termAt n j] := by simp [hu.1,hv.1]
  have rel := binary_rel (V := V) (r := 1) (.inr rfl)
  refine ⟨IsSemiformula.rel.mpr ⟨rel,vec⟩,fun M P sat h I => ?_⟩
  simpa only [nth_adjoin_zero,nth_adjoin_one,addrVal,hu.2,hv.2,edgeCode] using
    sat.atoms.rel _ _ _ _ I rel vec h

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
