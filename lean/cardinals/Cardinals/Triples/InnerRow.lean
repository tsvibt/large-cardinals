module

public import Cardinals.Triples.InnerElementary

/-!
# A single raw formula for coding each earlier region as a set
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

variable {P : V → Prop} (C : Templates V)

/-- Inside the innermost quantifier the slots are y, z, t, r.
The row of z must contain *exactly* the good names below t. -/
def rowTest := equivCode (edgeAt 0 1)
  (qqAnd (underAt 0 2) (C.good (1+1+1+1)))
def rowBody := qqAnd (underAt 0 2) (qqAll (rowTest C))
def rowClause := qqOr (qqNRel 2 0 ?[qqBvar 0,qqBvar 1]) (qqExs (rowBody C))
def rowCode := qqAll (rowClause C)

theorem row_test_sf : IsSemiformula ℒₛₑₜ (1+1+1+1) (rowTest C) :=
  equiv_form (edge_form lt4slot (Syntax.lt1.trans lt24slot))
    (IsSemiformula.and.mpr ⟨under_form lt4slot lt24slot,(C.rg _).1⟩)

theorem thirdBound : (2 : V) < 1+1+1 := by
  rw [show (1+1 : V) = 2 by norm_num]
  exact lt_add_one _

theorem row_body_sf : IsSemiformula ℒₛₑₜ (1+1+1) (rowBody C) :=
  IsSemiformula.and.mpr ⟨under_form (zero_lt_two.trans thirdBound) thirdBound,
    IsSemiformula.all.mpr (row_test_sf C)⟩

theorem row_neg_sf : IsSemiformula ℒₛₑₜ (1+1 : V) (qqNRel 2 0 ?[qqBvar 0,qqBvar 1]) :=
  IsSemiformula.nrel.mpr ⟨binary_rel (.inl rfl),
    terms_at (_root_.zero_lt_one.trans (lt_add_one _)) (lt_add_one _)⟩

theorem row_clause_sf : IsSemiformula ℒₛₑₜ (1+1) (rowClause C) :=
  IsSemiformula.or.mpr ⟨row_neg_sf,IsSemiformula.exs.mpr (row_body_sf C)⟩

theorem row_test_iff (sat : Compositional N P) (bd : rowTest C+(1+1+1+1) ≤ N)
    (y z t r : V) :
    P ⟪rowTest C,1+1+1+1,prepend y (prepend z (prepend t (prepend r 0)))⟫ ↔
      (interp P 1 y z ↔ Inside P t y) := by
  have h := Syntax.lt1.trans (lt24slot (V := V))
  have g := C.rg (1+1+1+1)
  let w := qqAnd (underAt 0 2) (C.good (1+1+1+1))
  have left : qqOr (neg ℒₛₑₜ w) (edgeAt 0 1)+(1+1+1+1) ≤ N :=
    subBudget bd (by simp [rowTest,equivCode,w])
  have right : qqOr (neg ℒₛₑₜ (edgeAt 0 1)) w+(1+1+1+1) ≤ N :=
    subBudget bd (by simp [rowTest,equivCode,w])
  have wb : w+(1+1+1+1) ≤ N := subBudget right (by simp)
  unfold rowTest
  rw [sat.equiv (edge_form lt4slot h) (IsSemiformula.and.mpr ⟨under_form lt4slot lt24slot,g.1⟩) bd,
    sat.edge lt4slot h (subBudget left (by simp)),
    sat.booleans.conj _ _ _ _ wb (under_form lt4slot lt24slot) g.1,
    sat.under lt4slot lt24slot (subBudget wb (by simp [w])),
    g.2 _ _ sat (subBudget wb (by simp [w]))]
  simp only [hd_addr,addr1,addr2,Inside]

def RegionRows (P : V → Prop) (r : V) :=
  ∀ t, interp P 0 t r → ∃ z, interp P 0 z r ∧ ∀ y, interp P 1 y z ↔ Inside P t y

theorem row_code_iff (sat : Compositional N P) (bd : rowCode C+1 ≤ N) (r : V) :
    P ⟪rowCode C,1,prepend r 0⟫ ↔ RegionRows P r := by
  have c : rowClause C+(1+1) ≤ N := bindBudget bd (by simp [rowCode])
  have ex : qqExs (rowBody C)+(1+1) ≤ N := subBudget c (by simp [rowClause])
  have b : rowBody C+(1+1+1) ≤ N := bindBudget ex (by simp)
  have al : qqAll (rowTest C)+(1+1+1) ≤ N := subBudget b (by simp [rowBody])
  refine (sat.quantifiers.all _ _ _ bd (row_clause_sf C)).trans (forall_congr' fun t => ?_)
  rw [rowClause, sat.booleans.disj _ _ _ _ c row_neg_sf (IsSemiformula.exs.mpr (row_body_sf C)),
    sat.atoms.nrel _ _ _ _ _ (binary_rel (.inl rfl))
      (terms_at (_root_.zero_lt_one.trans (lt_add_one _)) (lt_add_one _))
      (subBudget c (by simp [rowClause])),imp_iff_not_or]
  simp only [nth_adjoin_zero,nth_adjoin_one,addrVal,bound_position,hd_addr,addr1]
  refine or_congr Iff.rfl ((sat.quantifiers.exs _ _ _ ex (row_body_sf C)).trans
    (exists_congr fun z => ?_))
  have h2 := thirdBound (V := V)
  have h0 := zero_lt_two.trans h2
  rw [rowBody,sat.booleans.conj _ _ _ _ b (under_form h0 h2) (IsSemiformula.all.mpr (row_test_sf C)),
    sat.under h0 h2 (subBudget b (by simp [rowBody])),hd_addr,addr2,
    sat.quantifiers.all _ _ _ al (row_test_sf C)]
  exact and_congr Iff.rfl (forall_congr' fun y =>
    row_test_iff C sat (bindBudget al (by simp)) y z t r)

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
