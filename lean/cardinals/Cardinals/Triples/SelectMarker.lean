module

public import Cardinals.Triples.SelectSubstitution

/-!
# Moving the marker through an internal binary matrix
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

variable {P : V → Prop} {t : V}

/-- Source slots are marker, output, input. The common-bound formula
uses output, input, trial bound, marker, input set. -/
def markSlots : V := ?[qqBvar 3,qqBvar 0,qqBvar 1]
def markCode (u : V) := subst ℒₛₑₜ markSlots u
def AtMarker (P : V → Prop) (u I r x y : V) :=
  P ⟪u,1+1+1,prepend r (prepend y (prepend x I))⟫

theorem mark_vec : IsSemitermVec ℒₛₑₜ (1+1+1 : V) (1+1+1+1+1) markSlots := by
  simp [markSlots]
  exact thirdSlot.le

theorem mark_form (sf : IsSemiformula ℒₛₑₜ (1+1+1) u) :
    IsSemiformula ℒₛₑₜ (1+1+1+1+1) (markCode u) := sf.subst mark_vec

theorem Compositional.at_marker (sat : Compositional N P)
    (sf : IsSemiformula ℒₛₑₜ (1+1+1) u) (bd : u+(1+1+1) ≤ N)
    (cost : commonCode (markCode u)+(1+1) ≤ N) (I X r t x y : V) :
    atWitness P (markCode u) I X r t x y ↔ AtMarker P u I r x y := by
  apply Profile.Matrix.raw_substitute sat _ _ mark_vec sf bd (graph_budget cost)
  · intro i hi
    rcases (lt_succ_iff_le.mp hi).lt_or_eq with h|rfl
    · rcases (lt_succ_iff_le.mp h).lt_or_eq with h|rfl
      · have e : i = 0 := by
          have he := lt_succ_iff_le.mp (show i < 0+1 by simpa using h)
          exact le_antisymm he zero_le
        rw [e,markSlots,nth_adjoin_zero,addrVal,bound_position,hd_addr,
          show (3 : V) = 2+1 by norm_num,tl_addr,addr2]
      rw [markSlots,nth_adjoin_one,nth_adjoin_zero,addrVal,bound_position,hd_addr,addr1]
    rw [markSlots,nth_adjoin_succ,nth_adjoin_one,nth_adjoin_zero,addrVal,bound_position,addr1,
      show (1+1 : V) = 2 by norm_num,addr2]
  · intro i
    simp only [← add_assoc,tl_addr]

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
