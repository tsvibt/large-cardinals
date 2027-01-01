module

public import Cardinals.Triples.SelectBST

/-!
# The old substructure and exact old images in one arithmetic model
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

namespace Profile.Bottom

variable {P : V → Prop} {G : V → V → V → Prop} {M : V}

def interiorCost : V :=
  (aboveCode+(1+1)+(hopCode+(1+1+1+1)))+(lowCode+(1+1+1))+
    (limitTest+1+(existsCode limitTest+1))

theorem ArithmeticModel.interior (A : ArithmeticModel N s a P G) (data : WireData P M s)
    (sat : Compositional M P) (ranges : RangeRows P (s+1)) (bd : interiorCost ≤ M) :
    ∃ b, ArithmeticModel N s b P G ∧ Interior P s (s+1) (s+1+1) b := by
  unfold interiorCost at bd
  have left := le_self_add.trans bd
  have mid := le_add_self.trans bd
  have above : AboveBudget M := ⟨le_self_add.trans (le_self_add.trans left),
    le_add_self.trans (le_self_add.trans left)⟩
  have rows := data.old_rows sat above ranges
  have env := data.collectors sat ranges rows (le_add_self.trans left)
  have bounds := data.envelopes sat rows ranges env (le_self_add.trans mid) (le_add_self.trans mid)
  obtain ⟨b,hb,_,sys⟩ := A.system.relocate rows env data.regions
  exact ⟨b,⟨A.model,sys,A.numbers,A.records,A.origin⟩,sys,hb,data.regions,bounds,env⟩

open FFL.FirstOrder.SetTheory

/-- Uniform in the requested formula budget and numerical segment.
The smaller structure satisfies BST with the same numerical row as the
ambient interpretation. The two schemes here still use ambient truth. -/
theorem model_with_interior (f : V↓[ℒₒᵣ] ⊧ F) (k s : V) :
    ∃ N ≥ k+1, ∃ b, ∃ P : V → Prop, ∃ G : V → V → V → Prop,
      ArithmeticModel N s b P G ∧ AgreesBelow N P (s+1) (s+1+1) ∧
      RawCollection k P (s+1) ∧ Matrix.OldImages k P (s+1) G ∧
      ∃ K : Interior P s (s+1) (s+1+1) b, K.Sets↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧 := by
  obtain ⟨N,hN,costs⟩ := Matrix.graph_costs k
  obtain ⟨K⟩ := Matrix.templates_exist (V := V)
  obtain ⟨T,tab⟩ := K.table N
  obtain ⟨L,codes⟩ := Matrix.graph_codes K T k
  obtain ⟨B,_,budget⟩ := common_budget (k+L)
  let extra := B+(rangeCode+(1+1))+(L+2)+interiorCost
  obtain ⟨a,P,A,M,hM,data,sat⟩ := arithmetic_from_table f s extra tab
  obtain ⟨top,D,size,real⟩ := data.selected
  have main : B+(rangeCode+(1+1))+(L+2) ≤ M := le_self_add.trans hM
  have rb : rangeCode+(1+1) ≤ M := le_add_self.trans (le_self_add.trans main)
  have rows := real.range_rows sat size Wire.has_forward data.room top rb
  have bounds := data.agreement.bounded sat data.regions (k := k+L)
    (fun u hu => (budget u hu).trans (le_self_add.trans (le_self_add.trans main)))
  have collect := rows.collect bounds
  have raw : RawCollection k P (s+1) := fun u hu => collect u (hu.trans le_self_add)
  have graph : RawCollection L P (s+1) := fun u hu => collect u (hu.trans le_add_self)
  have images := Matrix.local_images tab sat A.model data.filter costs codes (le_add_self.trans main) graph
  obtain ⟨b,A',inner⟩ := A.interior data sat rows (le_add_self.trans hM)
  exact ⟨N,hN,b,P,_,A',A'.cutoffs.2,raw,images.old inner.copies inner.region A.model costs,
    inner,inner.bst⟩

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
