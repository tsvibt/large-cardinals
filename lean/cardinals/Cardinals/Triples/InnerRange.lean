module

public import Cardinals.Triples.InnerRow

/-!
# The larger quotient has a set whose elements are exactly the smaller quotient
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

namespace Profile.Bottom.Interior

open Profile.Matrix FFL.FirstOrder.SetTheory
variable {P : V → Prop} (K : Interior P s a d b)

include K in
theorem rows_below (sat : Compositional B P) (ranges : RangeRows P a)
    (good : Cuts (interp P 1) (Good (interp P 1)))
    (sep : Separation k P) (small : limitTest ≤ k) (bd : limitTest+1 ≤ B) :
    RegionRows P a := by
  intro t ht
  obtain ⟨r,hr,cover⟩ := ranges t ht
  have cut : Cuts (interp P 1) (fun i => interp P 0 i t) := by
    intro x
    obtain ⟨z,_,hit⟩ := sep _ small limit_form x (prepend t 0) 0
    exact ⟨z,fun j => (hit j).trans (and_congr Iff.rfl (sat.limit_iff bd j t))⟩
  obtain ⟨x,hx,mem⟩ := K.copies.filter K.region cut hr
  obtain ⟨z,hz,hit⟩ := K.copies.filter K.region good hx
  refine ⟨z,hz,fun y => (hit y).trans (and_congr ?_ Iff.rfl)⟩
  exact (mem y).trans (and_iff_right_of_imp (cover y))

/-- The code itself is the same at the two markers. After moving it,
the first marker becomes a legal choice for the quantified bound. -/
theorem range_set (C : Templates V) (sat : Compositional B P)
    (agree : AgreesBelow B P a d) (bd : rowCode C+1 ≤ B) (rows : RegionRows P a) :
    ∃ w : K.Wide, ∀ v : K.Wide, v ∈ w ↔ ∃ u, K.into u = v := by
  have old : OldArgs P a 0 := by
    intro i
    rw [zget_far zero_le]
    exact K.region.numbers 0 zero_le
  have fit : fitsAt B (rowCode C) (0+1) := by
    rw [zero_add]
    exact ⟨bd,IsSemiformula.all.mpr (row_clause_sf C)⟩
  have change := agree _ _ _ fit old
  rw [zero_add,row_code_iff C sat bd,row_code_iff C sat bd] at change
  obtain ⟨z,hz,hit⟩ := change.mp rows a K.region.between
  have gz : Good (interp P 1) z := good_of_down fun i hi => ((hit i).mp hi).2
  refine ⟨K.widePresentation.obj z ⟨hz,gz⟩,fun v => ⟨?_,?_⟩⟩
  · obtain ⟨i,hi,rfl⟩ := K.widePresentation.onto v
    intro h
    obtain ⟨j,hj,ij⟩ := K.widePresentation.obj_mem.mp h
    obtain ⟨oj,gj⟩ := (hit j).mp hj
    exact ⟨K.obj j oj gj,Subtype.ext (K.system.world.obj_eq.mpr ij.symm)⟩
  rintro ⟨u,rfl⟩
  obtain ⟨i,oi,gi,rfl⟩ := K.onto u
  exact K.system.world.literal ((hit i).mpr ⟨oi,gi⟩)

end Profile.Bottom.Interior

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
