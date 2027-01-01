module

public import Cardinals.Triples.PowerCodes

/-!
# Decode the bounded collector formula and its inner existential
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

theorem Compositional.test_iff (sat : Compositional N P)
    (bd : meetTest+(1+1+1+1+1) ≤ N) (x y t z j : V) :
    P ⟪meetTest,1+1+1+1+1,prepend j (prepend z (copyArgs x y t))⟫ ↔
      (interp P 1 j z ↔ interp P 1 j x ∧ interp P 1 j t) := by
  have h : qqOr (neg ℒₛₑₜ meetCode) (edgeAt 0 1)+(1+1+1+1+1) ≤ N :=
    subBudget bd (by simp [meetTest,equivCode])
  have b : edgeAt 0 1+(1+1+1+1+1) ≤ N := subBudget h (by simp)
  refine (sat.equiv (edge_form lt5slot lt15slot) meet_sf bd _).trans
    (iff_congr ?_ (sat.meet_iff (meet_bound bd) x y t z j))
  rw [sat.edge lt5slot lt15slot b,hd_addr,addr1]

theorem Compositional.copy_iff (sat : Compositional N P)
    (bd : copyCode+(1+1+1) ≤ N) (x y t : V) :
    P ⟪copyCode,1+1+1,copyArgs x y t⟫ ↔ ∃ z, interp P 1 z y ∧ Intersection P x t z := by
  have b : copyBody+(1+1+1+1) ≤ N := bindBudget bd (by simp [copyCode])
  have al : qqAll meetTest+(1+1+1+1) ≤ N := subBudget b (by simp [copyBody])
  have e : edgeAt 0 2+(1+1+1+1) ≤ N := subBudget b (by simp [copyBody])
  have h : IsSemiformula ℒₛₑₜ (1+1+1+1 : V) (qqAll meetTest) := by
    simpa using (test_sf (V := V))
  refine (sat.quantifiers.exs _ _ _ bd copy_body_sf).trans (exists_congr fun z => ?_)
  refine (sat.booleans.conj _ _ _ _ b (edge_form lt4slot lt24slot) h).trans
    (and_congr ?_ ?_)
  · rw [sat.edge lt4slot lt24slot e,copyArgs,hd_addr,addr2]
  exact (sat.quantifiers.all _ _ _ al test_sf).trans
    (forall_congr' fun j => sat.test_iff (test_bound bd) x y t z j)

theorem Compositional.collect_body (sat : Compositional N P)
    (bd : collectCode+1 ≤ N) (x y : V) :
    P ⟪qqAll copyCode,1+1,prepend y (prepend x 0)⟫ ↔ Collect P x y :=
  (sat.quantifiers.all _ _ _ (bindBudget bd (by simp [collectCode])) copy_sf).trans
    (forall_congr' fun t => sat.copy_iff (copy_bound bd) x y t)

theorem Compositional.collect_iff (sat : Compositional N P)
    (bd : collectCode+1 ≤ N) (x : V) :
    P ⟪collectCode,1,prepend x 0⟫ ↔ ∃ y, Collect P x y := by
  have sf : IsSemiformula ℒₛₑₜ (1+1 : V) (qqAll copyCode) := by simpa using (copy_sf (V := V))
  exact (sat.quantifiers.exs _ _ _ bd sf).trans (exists_congr fun y => sat.collect_body bd x y)

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
