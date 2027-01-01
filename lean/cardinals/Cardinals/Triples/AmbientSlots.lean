module

public import Cardinals.Triples.AmbientCode

/-!
# Free the old parameters and leave a second slot for the marker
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

def outerSlots (n : V) : V := qqBvar 0 ∷ fvarVec n
def outerCode (n c : V) := subst ℒₛₑₜ (outerSlots n) c

theorem outer_vec (n : V) : IsSemitermVec ℒₛₑₜ (n+1) (1+1) (outerSlots n) := by
  refine IsSemitermVec.iff.mpr ⟨by rw [outerSlots,len_adjoin,len_fvarVec],?_⟩
  intro i hi
  rcases zero_or_succ i with rfl|⟨j,rfl⟩
  · simp [outerSlots]
  rw [outerSlots,nth_adjoin_succ,nth_fvarVec n j (by simpa using hi)]
  simp

theorem outer_inst (n z r I : V) :
    Inst (n+1) (1+1) (outerSlots n) (prepend z I) (prepend z (prepend r I)) := by
  intro i hi
  rcases zero_or_succ i with rfl|⟨j,rfl⟩
  · rw [outerSlots,nth_adjoin_zero,addrVal,bound_position,hd_addr,hd_addr]
  rw [outerSlots,nth_adjoin_succ,nth_fvarVec n j (by simpa using hi),
    addrVal,free_position,← add_assoc,tl_addr,tl_addr,tl_addr]

def OuterRoom (k N : V) : Prop :=
  k ≤ N ∧ ∀ n c : V, c+(n+1) ≤ k → outerCode n c+(1+1) ≤ N

theorem outer_budget (k : V) : ∃ N, OuterRoom k N := by
  have ar : ℒₒᵣ-relation[V] (fun p y => y = outerCode (π₁ p) (π₂ p)+(1+1)) := by
    have : ℒₒᵣ-function₂[V] (subst ℒₛₑₜ) :=
      FFL.FirstOrder.Defined.to_definable ⟨(subst.defined (L := ℒₛₑₜ) (V := V)).df⟩
    have : ℒₒᵣ-function₁[V] fvarVec := FFL.FirstOrder.Defined.to_definable ⟨fvarVec_defined.df⟩
    have : ℒₒᵣ-function₂[V] adjoin := FFL.FirstOrder.Defined.to_definable ⟨adjoin_defined.df⟩
    unfold outerCode outerSlots
    definability
  obtain ⟨B,h⟩ := bounded_image ar (⟪k,k⟫+1) (fun _ _ => ⟨_,rfl⟩)
  refine ⟨k+B,le_self_add,?_⟩
  intro n c hn
  have b := pair_le_pair ((lt_add_one n).le.trans (le_add_self.trans hn)) (le_self_add.trans hn)
  obtain ⟨_,lt,rfl⟩ := h _ (lt_succ_iff_le.mpr b)
  simpa using lt.le.trans (show B ≤ k+B from le_add_self)

variable {P : V → Prop} {C : Templates V}

theorem outer_read (tab : C.Built N (N+1) T) (sat : Compositional B P) (big : T+N ≤ B)
    (room : OuterRoom k N) (sf : IsSemisentence ℒₛₑₜ (n+1) c) (h : c+(n+1) ≤ k)
    (z r I : V) :
    P ⟪lookup T (outerCode n c) (1+1),1+1,prepend z (prepend r I)⟫ ↔
    evalAt T P c (n+1) (prepend z I) :=
  (tab.truth sat big).substitute (outer_inst n z r I) (.inr sf) (outer_vec n)
    sf.isSemiformula (h.trans room.1) (room.2 n c h)

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
