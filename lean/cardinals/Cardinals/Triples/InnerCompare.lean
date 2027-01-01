module

public import Cardinals.Triples.InnerModel

/-!
# Changing markers in an internally coded set formula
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

variable {C : Templates V} {P : V → Prop}

def ReopenRoom (k N : V) : Prop :=
  k ≤ N ∧ ∀ n c : V, c+n ≤ k → subst ℒₛₑₜ (fvarVec n) c+0 ≤ N

theorem reopen_budget (k : V) : ∃ N, ∀ B ≥ N, ReopenRoom k B := by
  have ar : ℒₒᵣ-relation[V] (fun p y => y = subst ℒₛₑₜ (fvarVec (π₁ p)) (π₂ p)+0) := by
    have : ℒₒᵣ-function₂[V] (subst ℒₛₑₜ) :=
      FFL.FirstOrder.Defined.to_definable ⟨(subst.defined (L := ℒₛₑₜ) (V := V)).df⟩
    have : ℒₒᵣ-function₁[V] fvarVec := FFL.FirstOrder.Defined.to_definable ⟨fvarVec_defined.df⟩
    definability
  obtain ⟨B,h⟩ := bounded_image ar (⟪k,k⟫+1) (fun _ _ => ⟨_,rfl⟩)
  refine ⟨k+B,fun M hm => ⟨le_self_add.trans hm,?_⟩⟩
  intro n c hn
  have b := pair_le_pair (le_add_self.trans hn) (le_self_add.trans hn)
  obtain ⟨_,lt,rfl⟩ := h _ (lt_succ_iff_le.mpr b)
  simpa using lt.le.trans (le_add_self.trans hm)

/-- The raw comparison moves the *first* bound slot. Free the bound
variables first so the new marker occupies that slot. -/
theorem InnerTable.compare (tab : InnerTable C N T)
    (sat : Compositional B P) (big : T+(N+1) ≤ B) (agree : AgreesBelow B P a d)
    (room : ReopenRoom k N) (sf : IsSemisentence ℒₛₑₜ n c) (h : c+n ≤ k)
    (old : OldArgs P a I) :
    innerSat T P a c n I ↔ innerSat T P d c n I := by
  have w : IsSemitermVec ℒₛₑₜ n 0 (fvarVec n) := by
    refine IsSemitermVec.iff.mpr ⟨len_fvarVec n,?_⟩
    intro i hi
    rw [nth_fvarVec n i hi]
    simp
  have inst : Inst n 0 (fvarVec n) I I := by
    intro i hi
    rw [nth_fvarVec n i hi,addrVal,free_position,add_zero]
  have bd := room.2 n c h
  have form := sf.isSemiformula.subst w
  have change (u) := (tab.truth sat big u).substitute inst (.inr sf) w sf.isSemiformula
    (h.trans room.1) bd
  rw [← change a,← change d,tab.read sat big (Marked.start a I) form bd,
    tab.read sat big (Marked.start d I) form bd]
  exact agree _ _ I ⟨cost T bd big,tab.form form bd⟩ old

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
