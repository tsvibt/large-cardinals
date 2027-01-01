module

public import Cardinals.Triples.ClauseUniform

/-!
# An existential formula for a transitive set containing two objects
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

def HoldsBoth (P : V → Prop) (x y z : V) :=
  interp P 1 x z ∧ interp P 1 y z ∧
    ∀ t j, interp P 1 j t → interp P 1 t z → interp P 1 j z

def edgeAt (i j : V) : V := qqRel 2 1 ?[qqBvar i,qqBvar j]
def missingAt (i j : V) : V := qqNRel 2 1 ?[qqBvar i,qqBvar j]

def transBody : V := qqOr (missingAt 0 1) (qqOr (missingAt 1 2) (edgeAt 0 2))
def encloseBody : V := qqAnd (edgeAt 1 0) (qqAnd (edgeAt 2 0) (qqAll (qqAll transBody)))
def encloseCode : V := qqExs encloseBody

theorem terms_at (hi : i < n) (hj : j < n) :
    IsSemitermVec ℒₛₑₜ (2 : V) n ?[qqBvar i,qqBvar j] := by simp [hi,hj]

theorem Compositional.edge (sat : Compositional N P) (hi : i < n) (hj : j < n)
    (bd : edgeAt i j+n ≤ N) (I : V) :
    P ⟪edgeAt i j,n,I⟫ ↔ interp P 1 (zget I i) (zget I j) := by
  have h := sat.atoms.rel _ _ _ _ I (binary_rel (.inr rfl)) (terms_at hi hj) bd
  simpa only [nth_adjoin_zero,nth_adjoin_one,addrVal,bound_position,edgeAt] using h

theorem Compositional.missing (sat : Compositional N P) (hi : i < n) (hj : j < n)
    (bd : missingAt i j+n ≤ N) (I : V) :
    P ⟪missingAt i j,n,I⟫ ↔ ¬interp P 1 (zget I i) (zget I j) := by
  have h := sat.atoms.nrel _ _ _ _ I (binary_rel (.inr rfl)) (terms_at hi hj) bd
  simpa only [nth_adjoin_zero,nth_adjoin_one,addrVal,bound_position,missingAt] using h

theorem edge_form (hi : i < n) (hj : j < n) : IsSemiformula ℒₛₑₜ n (edgeAt i j) :=
  IsSemiformula.rel.mpr ⟨binary_rel (.inr rfl),terms_at hi hj⟩

theorem missing_form (hi : i < n) (hj : j < n) : IsSemiformula ℒₛₑₜ n (missingAt i j) :=
  IsSemiformula.nrel.mpr ⟨binary_rel (.inr rfl),terms_at hi hj⟩

theorem trans_form (hn : 2 < n) : IsSemiformula ℒₛₑₜ n (transBody : V) := by
  have h1 := (by norm_num : (1 : V) < 2).trans hn
  have h0 := _root_.zero_lt_one.trans h1
  exact IsSemiformula.or.mpr ⟨missing_form h0 h1,IsSemiformula.or.mpr
    ⟨missing_form h1 hn,edge_form h0 hn⟩⟩

theorem addr1 (x y I : V) : zget (prepend x (prepend y I)) 1 = y := by
  rw [show (1 : V) = 0+1 by simp,tl_addr,hd_addr]

theorem addr2 (x y z I : V) : zget (prepend x (prepend y (prepend z I))) 2 = z := by
  rw [show (2 : V) = 0+1+1 by norm_num,tl_addr,tl_addr,hd_addr]

theorem Compositional.trans_body (sat : Compositional N P)
    (hn : 2 < n) (bd : transBody+n ≤ N) (z t j I : V) :
    P ⟪transBody,n,prepend j (prepend t (prepend z I))⟫ ↔
      (interp P 1 j t → interp P 1 t z → interp P 1 j z) := by
  have h1 := (by norm_num : (1 : V) < 2).trans hn
  have h0 := _root_.zero_lt_one.trans h1
  have right : qqOr (missingAt 1 2) (edgeAt 0 2)+n ≤ N := subBudget bd (by simp [transBody])
  unfold transBody at bd ⊢
  rw [sat.booleans.disj _ _ _ _ bd (missing_form h0 h1)
      (IsSemiformula.or.mpr ⟨missing_form h1 hn,edge_form h0 hn⟩),
    sat.booleans.disj _ _ _ _ right (missing_form h1 hn) (edge_form h0 hn),
    sat.missing h0 h1 (subBudget bd (by simp)),sat.missing h1 hn (subBudget right (by simp)),
    sat.edge h0 hn (subBudget right (by simp)),addr2,addr1,hd_addr]
  tauto

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
