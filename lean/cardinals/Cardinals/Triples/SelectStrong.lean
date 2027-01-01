module

public import Cardinals.Triples.SelectOutput
public import Cardinals.Triples.SelectInnerModel

/-!
# Strong Collection for matrices that can refer to the smaller region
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

def MarkerBudget (N u : V) :=
  OutputBudget N u ∧ commonCode (markCode u)+(1+1) ≤ N ∧ existsCode (outputTest u)+1 ≤ N

def markerCost (u : V) :=
  (u+(1+1+1)+(raised u+(1+1+1)))+(raised (raised u)+(1+1+1)+(outputTest u+1))+markCode u

theorem marker_budget (k : V) : ∃ M, ∀ N ≥ M, ∀ u ≤ k, MarkerBudget N u := by
  have ar : ℒₒᵣ-relation[V] (fun u a => a = markerCost u) := by
    have : ℒₒᵣ-function₂[V] qqAnd := FFL.FirstOrder.Defined.to_definable ⟨qqAnd_defined.df⟩
    have : ℒₒᵣ-function₁[V] qqExs := FFL.FirstOrder.Defined.to_definable ⟨qqExsists_defined.df⟩
    have : ℒₒᵣ-function₂[V] (subst ℒₛₑₜ) :=
      FFL.FirstOrder.Defined.to_definable ⟨(subst.defined (L := ℒₛₑₜ) (V := V)).df⟩
    have : ℒₒᵣ-function₁[V] (Bootstrapping.shift ℒₛₑₜ) :=
      FFL.FirstOrder.Defined.to_definable ⟨(Bootstrapping.shift.defined (L := ℒₛₑₜ) (V := V)).df⟩
    unfold markerCost outputTest outputGraph raised markCode
    definability
  obtain ⟨b,bound⟩ := bounded_image ar (k+1) (fun _ _ => ⟨_,rfl⟩)
  obtain ⟨l,_,cb⟩ := common_budget b
  obtain ⟨q,_,_,sb⟩ := separation_budget b
  refine ⟨b+l+q,fun N h u hu => ?_⟩
  obtain ⟨_,small,rfl⟩ := bound u (lt_succ_iff_le.mpr hu)
  unfold markerCost at small
  have main := le_self_add.trans small.le
  have left := le_self_add.trans main
  have right := le_add_self.trans main
  have bn : b ≤ N := le_self_add.trans (le_self_add.trans h)
  have out := le_add_self.trans right
  exact ⟨⟨le_self_add.trans (left.trans bn),le_add_self.trans (left.trans bn),
    le_self_add.trans (right.trans bn),out.trans bn⟩,
    (cb _ (le_add_self.trans small.le)).trans (le_add_self.trans (le_self_add.trans h)),
    (sb _ (le_self_add.trans out)).trans (le_add_self.trans h)⟩

/-- Strong Collection in the raw language. The matrix may use the
marker even though the marker itself is outside the domain. -/
def StrongCollection (k : V) (P : V → Prop) (a : V) :=
  ∀ u ≤ k, IsSemiformula ℒₛₑₜ (1+1+1) u → ∀ I X, OldArgs P a I → interp P 0 X a →
    (∀ x, interp P 1 x X → ∃ y, interp P 0 y a ∧ AtMarker P u I a x y) →
    ∃ Y, interp P 0 Y a ∧
      (∀ x, interp P 1 x X → ∃ y, interp P 1 y Y ∧ AtMarker P u I a x y) ∧
      ∀ y, interp P 1 y Y → ∃ x, interp P 1 x X ∧ AtMarker P u I a x y

theorem AgreesBelow.marker_cover (agree : AgreesBelow N P a d)
    (sat : Compositional N P) (reg : Regions P s a d) (ranges : RangeRows P a)
    (sf : IsSemiformula ℒₛₑₜ (1+1+1) u) (bd : MarkerBudget N u)
    (args : OldArgs P a I) (row : interp P 0 X a)
    (total : ∀ x, interp P 1 x X → ∃ y, interp P 0 y a ∧ AtMarker P u I a x y) :
    ∃ r, interp P 0 r a ∧ ∀ x, interp P 1 x X →
      ∃ y, interp P 1 y r ∧ AtMarker P u I a x y := by
  have fit : fitsAt N u (1+1+1) := ⟨bd.1.1,sf⟩
  have outer (x) (hx : interp P 1 x X) :
      ∃ y, interp P 0 y a ∧ atWitness P (markCode u) I X d a x y := by
    obtain ⟨y,hy,hit⟩ := total x hx
    have old := (args.cons (reg.closed x X hx row)).cons hy
    exact ⟨y,hy,(sat.at_marker sf bd.1.1 bd.2.1 I X d a x y).mpr ((agree _ _ _ fit old).mp hit)⟩
  obtain ⟨t,ht,all⟩ := agree.reflect_bound sat reg (mark_form sf) bd.2.1 args row outer
  obtain ⟨r,hr,cover⟩ := ranges t ht
  refine ⟨r,hr,fun x hx => ?_⟩
  obtain ⟨y,⟨low,_⟩,hit⟩ := all x hx
  exact ⟨y,cover y low,(sat.at_marker sf bd.1.1 bd.2.1 I X a t x y).mp hit⟩

theorem Profile.WireData.strong_collection (data : Profile.WireData P N s) (sat : Compositional N P)
    (ranges : RangeRows P (s+1)) (env : OldCollectors P (s+1))
    (budget : ∀ u ≤ k, MarkerBudget N u) : StrongCollection k P (s+1) := by
  intro u hu sf I X args old total
  have bd := budget u hu
  obtain ⟨r,hr,cover⟩ := data.agreement.marker_cover sat data.regions ranges sf bd args old total
  obtain ⟨_,D,size,real⟩ := data.selected
  have root : Rooted (cutCondition s) := fun _ _ _ _ h => h.1 0 zero_le
  have cut : Cuts (interp P 1) (fun y => ∃ x, interp P 1 x X ∧ AtMarker P u I (s+1) x y) := by
    intro b
    obtain ⟨z,_,hit⟩ := real.separates (cutTest Wire.rel Wire.rel_def N D s) root size data.room sat
      (output_form sf) bd.2.2 b (prepend X (prepend (s+1) I)) 0
    exact ⟨z,fun y => (hit y).trans (and_congr Iff.rfl (sat.output_iff sf bd.1 I (s+1) X y))⟩
  obtain ⟨Y,hY,mem⟩ := env.filter data.regions cut hr
  refine ⟨Y,hY,?_,fun y hy => ((mem y).mp hy).2⟩
  intro x hx
  obtain ⟨y,hy,hit⟩ := cover x hx
  exact ⟨y,(mem y).mpr ⟨hy,x,hx,hit⟩,hit⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
