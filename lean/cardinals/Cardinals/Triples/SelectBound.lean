module

public import Cardinals.Triples.SelectCompare
public import Cardinals.Triples.PowerCodes

/-!
# Encoding the existence of a common witness bound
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

def underAt (i j : V) : V := qqRel 2 0 ?[qqBvar i,qqBvar j]

theorem under_form (hi : i < n) (hj : j < n) : IsSemiformula ℒₛₑₜ n (underAt i j) :=
  IsSemiformula.rel.mpr ⟨binary_rel (.inl rfl),terms_at hi hj⟩

theorem Compositional.under (sat : Compositional N P) (hi : i < n) (hj : j < n)
    (bd : underAt i j+n ≤ N) (I : V) :
    P ⟪underAt i j,n,I⟫ ↔ interp P 0 (zget I i) (zget I j) := by
  have h := sat.atoms.rel _ _ _ _ I (binary_rel (.inl rfl)) (terms_at hi hj) bd
  simpa only [nth_adjoin_zero,nth_adjoin_one,addrVal,bound_position,underAt] using h

/-- At the innermost quantifier the slots are y, x, t, r, X followed
by the free parameters. The two tests require y below t and inside r. -/
def witnessBody (u : V) : V := qqAnd (qqAnd (underAt 0 2) (underAt 0 3)) u
def everyBody (u : V) : V := qqOr (missingAt 0 3) (qqExs (witnessBody u))
def commonBody (u : V) : V := qqAnd (underAt 0 1) (qqAll (everyBody u))
def commonCode (u : V) : V := qqExs (commonBody u)

theorem thirdSlot : (3 : V) < 1+1+1+1 := by
  rw [show (1+1+1+1 : V) = 4 by norm_num]
  exact Syntax.lt3

theorem witness_form (sf : IsSemiformula ℒₛₑₜ (1+1+1+1+1) u) :
    IsSemiformula ℒₛₑₜ (1+1+1+1+1) (witnessBody u) :=
  IsSemiformula.and.mpr ⟨IsSemiformula.and.mpr ⟨under_form lt5slot lt25slot,
    under_form lt5slot (thirdSlot.trans (lt_add_one _))⟩,sf⟩

theorem every_form (sf : IsSemiformula ℒₛₑₜ (1+1+1+1+1) u) :
    IsSemiformula ℒₛₑₜ (1+1+1+1) (everyBody u) := by
  refine IsSemiformula.or.mpr ⟨missing_form lt4slot thirdSlot,?_⟩
  simpa using witness_form sf

theorem common_form (sf : IsSemiformula ℒₛₑₜ (1+1+1+1+1) u) :
    IsSemiformula ℒₛₑₜ (1+1+1) (commonBody u) := by
  have h := (lt_add_one (1 : V)).trans (lt_add_one _)
  refine IsSemiformula.and.mpr ⟨under_form (_root_.zero_lt_one.trans h) h,?_⟩
  simpa using every_form sf

def atWitness (P : V → Prop) (u I X r t x y : V) :=
  P ⟪u,1+1+1+1+1,prepend y (prepend x (prepend t (prepend r (prepend X I))))⟫

theorem Compositional.witness_body (sat : Compositional N P)
    (sf : IsSemiformula ℒₛₑₜ (1+1+1+1+1) u) (bd : witnessBody u+(1+1+1+1+1) ≤ N)
    (I X r t x y : V) :
    P ⟪witnessBody u,1+1+1+1+1,prepend y (prepend x (prepend t (prepend r (prepend X I))))⟫ ↔
      (interp P 0 y t ∧ interp P 0 y r) ∧ atWitness P u I X r t x y := by
  have h3 := thirdSlot.trans (lt_add_one (1+1+1+1 : V))
  have two := IsSemiformula.and.mpr ⟨under_form (V := V) lt5slot lt25slot,under_form lt5slot h3⟩
  have b : qqAnd (underAt 0 2) (underAt 0 3)+(1+1+1+1+1) ≤ N :=
    subBudget bd (by simp [witnessBody])
  have e : zget (prepend y (prepend x (prepend t (prepend r (prepend X I))))) 3 = r := by
    rw [show (3 : V) = 2+1 by norm_num,tl_addr,addr2]
  unfold witnessBody at bd ⊢
  rw [sat.booleans.conj _ _ _ _ bd two sf,sat.booleans.conj _ _ _ _ b
        (under_form lt5slot lt25slot) (under_form lt5slot h3),
      sat.under lt5slot lt25slot (subBudget b (by simp)),
      sat.under lt5slot h3 (subBudget b (by simp)),hd_addr,addr2,e]
  rfl

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
