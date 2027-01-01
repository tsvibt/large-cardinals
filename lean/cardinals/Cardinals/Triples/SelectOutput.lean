module

public import Cardinals.Triples.SelectShift
public import Cardinals.Triples.ReplFilter

/-!
# Testing whether a name is the output of a matrix with a marker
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

variable {P : V → Prop}

/-- In the unary test the two free parameters are X and the marker.
Inside the existential quantifier the bound slots are x and y. -/
def outputSlots : V := ?[qqFvar 1,qqBvar 1,qqBvar 0]
def raised (u : V) := Bootstrapping.shift ℒₛₑₜ u
def outputGraph (u : V) := subst ℒₛₑₜ outputSlots (raised (raised u))
def outputTest (u : V) := qqExs (qqAnd Profile.Matrix.inDomain (outputGraph u))

theorem output_vec : IsSemitermVec ℒₛₑₜ (1+1+1 : V) 2 outputSlots := by
  simp [outputSlots]

theorem output_form (sf : IsSemiformula ℒₛₑₜ (1+1+1) u) :
    IsSemiformula ℒₛₑₜ 1 (outputTest u) := by
  apply IsSemiformula.exs.mpr
  rw [show (1+1 : V) = 2 by norm_num]
  exact IsSemiformula.and.mpr ⟨Profile.Matrix.domain_form,sf.shift.shift.subst output_vec⟩

def OutputBudget (N u : V) :=
  u+(1+1+1) ≤ N ∧ raised u+(1+1+1) ≤ N ∧ raised (raised u)+(1+1+1) ≤ N ∧ outputTest u+1 ≤ N

theorem Compositional.output_graph (sat : Compositional N P)
    (sf : IsSemiformula ℒₛₑₜ (1+1+1) u) (bd : OutputBudget N u) (cost : outputGraph u+2 ≤ N)
    (I a X x y : V) :
    P ⟪outputGraph u,2,prepend x (prepend y (prepend X (prepend a I)))⟫ ↔ AtMarker P u I a x y := by
  have ma := (((Profile.Matrix.Move.insert a I).lift x).lift y).lift a
  have mx := (((Profile.Matrix.Move.insert X (prepend a I)).lift x).lift y).lift a
  rw [zero_add] at ma mx
  have one := Profile.Matrix.raw_shift sat ma sf bd.1 bd.2.1
  have two := Profile.Matrix.raw_shift sat mx sf.shift bd.2.1 bd.2.2.1
  refine Iff.trans ?_ (two.trans one)
  apply Profile.Matrix.raw_substitute sat _ _ output_vec sf.shift.shift bd.2.2.1 cost
  · intro i hi
    rcases (lt_succ_iff_le.mp hi).lt_or_eq with h|rfl
    · rcases (lt_succ_iff_le.mp h).lt_or_eq with h|rfl
      · have e : i = 0 := le_antisymm
          (lt_succ_iff_le.mp (show i < 0+1 by simpa using h)) zero_le
        rw [e,outputSlots,nth_adjoin_zero,addrVal,free_position,hd_addr,
          show (1 : V)+2 = 2+1 from add_comm _ _,tl_addr,addr2]
      rw [outputSlots,nth_adjoin_one,nth_adjoin_zero,addrVal,bound_position,addr1,addr1]
    rw [outputSlots,nth_adjoin_succ,nth_adjoin_one,nth_adjoin_zero,addrVal,bound_position,hd_addr,
      show (1+1 : V) = 2 by norm_num,addr2]
  · intro i
    rw [show (2 : V) = 1+1 by norm_num]
    simp only [← add_assoc,tl_addr]

theorem Compositional.output_iff (sat : Compositional N P)
    (sf : IsSemiformula ℒₛₑₜ (1+1+1) u) (bd : OutputBudget N u) (I a X y : V) :
    P ⟪outputTest u,1,prepend y (prepend X (prepend a I))⟫ ↔
      ∃ x, interp P 1 x X ∧ AtMarker P u I a x y := by
  have eq : (1+1 : V) = 2 := by norm_num
  have h : IsSemiformula ℒₛₑₜ 2 (outputGraph u) := sf.shift.shift.subst output_vec
  have f : IsSemiformula ℒₛₑₜ (1+1) (qqAnd Profile.Matrix.inDomain (outputGraph u)) := by
    rw [eq]
    exact IsSemiformula.and.mpr ⟨Profile.Matrix.domain_form,h⟩
  have d : qqAnd Profile.Matrix.inDomain (outputGraph u)+(1+1) ≤ N :=
    bindBudget bd.2.2.2 (by simp [outputTest])
  unfold outputTest
  rw [sat.quantifiers.exs _ _ _ bd.2.2.2 f,eq]
  rw [eq] at d
  refine exists_congr fun x => ?_
  rw [sat.booleans.conj _ _ _ _ d Profile.Matrix.domain_form h,
    sat.output_graph sf bd (subBudget d (by simp))]
  have dom := sat.atoms.rel _ _ _ _ (prepend x (prepend y (prepend X (prepend a I))))
    (binary_rel (.inr rfl)) Profile.Matrix.domain_vec (subBudget d (by simp [Profile.Matrix.inDomain]))
  exact and_congr (by simpa [addrVal,free_position,bound_position,Profile.Matrix.inDomain,hd_addr,addr2] using dom)
    Iff.rfl

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
