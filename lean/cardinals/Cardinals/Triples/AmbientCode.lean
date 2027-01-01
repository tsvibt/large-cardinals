module

public import Cardinals.Triples.InnerPair

/-!
# Describe the entire region by its raw membership row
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

variable {P : V → Prop}

/-- z lists every good name below r and no others. It need not be below r. -/
def ExactRow (P : V → Prop) (r z : V) := ∀ y, interp P 1 y z ↔ Inside P r y

theorem ExactRow.good (h : ExactRow P a z) : Good (interp P 1) z :=
  good_of_down fun i hi => ((h i).mp hi).2

theorem ExactRow.same (h : ExactRow P a z) (g : ExactRow P a y)
    (w : Profile.World (interp P 1)) : Related (interp P 1) z y :=
  w.twins (fun i => (h i).trans (g i).symm)

variable (C : Templates V)

/-- The slots at the test are y,z,r. Extra parameters follow r. -/
def exactTest := equivCode (edgeAt 0 1) (qqAnd (underAt 0 2) (C.good (1+1+1)))
def withRow (u : V) := qqExs (qqAnd (qqAll (exactTest C)) u)

theorem exact_sf : IsSemiformula ℒₛₑₜ (1+1+1) (exactTest C) :=
  equiv_form (edge_form (zero_lt_two.trans thirdBound) (Syntax.lt1.trans thirdBound))
    (IsSemiformula.and.mpr ⟨under_form (zero_lt_two.trans thirdBound) thirdBound,(C.rg _).1⟩)

theorem withRow_sf (sf : IsSemiformula ℒₛₑₜ (1+1) u) :
    IsSemiformula ℒₛₑₜ 1 (withRow C u) :=
  IsSemiformula.exs.mpr (IsSemiformula.and.mpr ⟨IsSemiformula.all.mpr (exact_sf C),sf⟩)

theorem exact_iff (sat : Compositional N P) (bd : exactTest C+(1+1+1) ≤ N)
    (y z t I : V) :
    P ⟪exactTest C,1+1+1,prepend y (prepend z (prepend t I))⟫ ↔
      (interp P 1 y z ↔ Inside P t y) := by
  have h := Syntax.lt1.trans (thirdBound (V := V))
  have g := C.rg (1+1+1)
  let w := qqAnd (underAt 0 2) (C.good (1+1+1))
  have left : qqOr (neg ℒₛₑₜ w) (edgeAt 0 1)+(1+1+1) ≤ N :=
    subBudget bd (by simp [exactTest,equivCode,w])
  have right : qqOr (neg ℒₛₑₜ (edgeAt 0 1)) w+(1+1+1) ≤ N :=
    subBudget bd (by simp [exactTest,equivCode,w])
  have wb : w+(1+1+1) ≤ N := subBudget right (by simp)
  unfold exactTest
  rw [sat.equiv (edge_form (zero_lt_two.trans thirdBound) h) (IsSemiformula.and.mpr ⟨under_form (zero_lt_two.trans thirdBound) thirdBound,g.1⟩) bd,
    sat.edge (zero_lt_two.trans thirdBound) h (subBudget left (by simp)),
    sat.booleans.conj _ _ _ _ wb (under_form (zero_lt_two.trans thirdBound) thirdBound) g.1,
    sat.under (zero_lt_two.trans thirdBound) thirdBound (subBudget wb (by simp [w])),
    g.2 _ _ sat (subBudget wb (by simp [w]))]
  simp only [hd_addr,addr1,addr2,Inside]


theorem withRow_iff (sat : Compositional B P) (sf : IsSemiformula ℒₛₑₜ (1+1) u)
    (bd : withRow C u+1 ≤ B) (r I : V) :
    P ⟪withRow C u,1,prepend r I⟫ ↔
      ∃ z, ExactRow P r z ∧ P ⟪u,1+1,prepend z (prepend r I)⟫ := by
  have form := IsSemiformula.all.mpr (exact_sf C)
  have h : qqAnd (qqAll (exactTest C)) u+(1+1) ≤ B := bindBudget bd (by simp [withRow])
  have l : qqAll (exactTest C)+(1+1) ≤ B := subBudget h (by simp)
  refine (sat.quantifiers.exs _ _ _ bd (IsSemiformula.and.mpr ⟨form,sf⟩)).trans
    (exists_congr fun z => ?_)
  rw [sat.booleans.conj _ _ _ _ h form sf,sat.quantifiers.all _ _ _ l (exact_sf C)]
  exact and_congr (forall_congr' fun y => exact_iff C sat (bindBudget l (by simp)) y z r I) Iff.rfl

theorem transfer_row (sat : Compositional B P) (agree : AgreesBelow B P a d)
    (sf : IsSemiformula ℒₛₑₜ (1+1) u) (bd : withRow C u+1 ≤ B) (old : OldArgs P a I) :
    (∃ z, ExactRow P a z ∧ P ⟪u,1+1,prepend z (prepend a I)⟫) ↔
    (∃ z, ExactRow P d z ∧ P ⟪u,1+1,prepend z (prepend d I)⟫) := by
  have fit : fitsAt B (withRow C u) (0+1) := by
    rw [zero_add]
    exact ⟨bd,withRow_sf C sf⟩
  simpa only [zero_add,withRow_iff C sat sf bd] using agree _ _ _ fit old

theorem two_rows (sat : Compositional B P) (agree : AgreesBelow B P a d)
    (reg : Regions P s a d) (bd : rowCode C+1 ≤ B) (bt : withRow C qqVerum+1 ≤ B)
    (rows : RegionRows P a) :
    (∃ x, interp P 0 x d ∧ ExactRow P a x) ∧ ∃ y, ExactRow P d y := by
  have old : OldArgs P a 0 := by
    intro i
    rw [zget_far zero_le]
    exact reg.numbers 0 zero_le
  have fit : fitsAt B (rowCode C) (0+1) := by
    rw [zero_add]
    exact ⟨bd,IsSemiformula.all.mpr (row_clause_sf C)⟩
  have change := agree _ _ _ fit old
  rw [zero_add,row_code_iff C sat bd,row_code_iff C sat bd] at change
  obtain ⟨z,hz,hit⟩ := change.mp rows a reg.between
  have h : qqAnd (qqAll (exactTest C)) qqVerum+(1+1) ≤ B := bindBudget bt (by simp [withRow])
  obtain ⟨y,hy,_⟩ := (transfer_row C sat agree (by simp) bt old).mp
    ⟨z,hit,sat.booleans.top _ _ (subBudget h (by simp))⟩
  exact ⟨⟨z,hz,hit⟩,y,hy⟩

theorem wrapper_budget (T : V) : ∃ k, ∀ u ≤ T, withRow C u+1 ≤ k := by
  have ar : ℒₒᵣ-relation[V] (fun u y => y = withRow C u+1) := by
    have : ℒₒᵣ-function₁[V] qqExs := FFL.FirstOrder.Defined.to_definable ⟨qqExsists_defined.df⟩
    have : ℒₒᵣ-function₂[V] qqAnd := FFL.FirstOrder.Defined.to_definable ⟨qqAnd_defined.df⟩
    unfold withRow
    definability
  obtain ⟨k,bound⟩ := bounded_image ar (T+1) (fun _ _ => ⟨_,rfl⟩)
  refine ⟨k,fun u hu => ?_⟩
  obtain ⟨_,h,rfl⟩ := bound u (lt_succ_iff_le.mpr hu)
  exact h.le

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
