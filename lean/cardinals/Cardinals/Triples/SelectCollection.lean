module

public import Cardinals.Triples.SelectCover
public import Cardinals.Triples.SelectModel

/-!
# Collection for ambient binary formulas on the smaller region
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

/-- All inputs, witnesses, parameters and the collecting row lie in the
smaller region. The matrix itself uses ambient compositional truth. -/
def RawCollection (k : V) (P : V → Prop) (a : V) :=
  ∀ u ≤ k, IsSemiformula ℒₛₑₜ 2 u → ∀ I X, OldArgs P a I → interp P 0 X a →
    (∀ x, interp P 1 x X → ∃ y, interp P 0 y a ∧ P ⟪u,2,prepend y (prepend x I)⟫) →
    ∃ r, interp P 0 r a ∧ ∀ x, interp P 1 x X →
      ∃ y, interp P 1 y r ∧ P ⟪u,2,prepend y (prepend x I)⟫

theorem RangeRows.collect (rows : RangeRows P a) (bounds : BoundedWitnesses k P a) :
    RawCollection k P a := by
  intro u hu sf I X old row total
  obtain ⟨t,ht,all⟩ := bounds u hu sf I X old row total
  obtain ⟨r,hr,covers⟩ := rows t ht
  refine ⟨r,hr,?_⟩
  intro x hx
  obtain ⟨y,low,_,hit⟩ := all x hx
  exact ⟨y,covers y low,hit⟩

namespace Profile.Bottom

variable {G : V → V → V → Prop}

theorem ArithmeticModel.range_rows (A : ArithmeticModel N s a P G) (bd : rangeCode+(1+1) ≤ N) :
    RangeRows P (s+1) := by
  obtain ⟨M,data,sat,le⟩ := A.origin
  obtain ⟨top,D,size,real⟩ := data.selected
  exact real.range_rows sat size Wire.has_forward data.room top (bd.trans le)

theorem ArithmeticModel.collection (A : ArithmeticModel N s a P G)
    (bd : rangeCode+(1+1) ≤ N) (budget : ∀ u ≤ k, commonCode u+(1+1) ≤ N) :
    RawCollection k P (s+1) :=
  (A.range_rows bd).collect (A.witnesses budget)

/-- The two-region comparison, actual covers and a uniform collection
scheme all hold on the raw names of one arithmetic model. -/
theorem model_with_collection (f : V↓[ℒₒᵣ] ⊧ F) (k s : V) :
    ∃ N ≥ k+1, ∃ a, ∃ P : V → Prop, ∃ G : V → V → V → Prop,
      ArithmeticModel N s a P G ∧ Regions P s (s+1) (s+1+1) ∧
      AgreesBelow N P (s+1) (s+1+1) ∧ RangeRows P (s+1) ∧ RawCollection k P (s+1) := by
  obtain ⟨L,hL,bd⟩ := common_budget k
  let N := L+(rangeCode+(1+1))
  obtain ⟨a,P,G,A⟩ := arithmetic_model f N s
  have rows := A.range_rows le_add_self
  have bounds := A.witnesses (k := k) (fun u hu => (bd u hu).trans le_self_add)
  exact ⟨N,hL.trans le_self_add,a,P,G,A,A.cutoffs.1,A.cutoffs.2,rows,rows.collect bounds⟩

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
