module

public import Cardinals.Triples.SelectCollection
public import Cardinals.Triples.ReplBudget

/-!
# Exact quotient images for functions with old witnesses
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

variable {P : V → Prop} {G : V → V → V → Prop} {t M : V} {K : Templates V}

/-- This is a pointwise condition. No common bound or collecting set is supplied. -/
def OldWitnesses (P : V → Prop) (a : V) (G : V → V → V → Prop) (t I X : V) :=
  ∀ x, interp P 1 x X → ∃ y, interp P 0 y a ∧ Good (interp P 1) y ∧ Graph G t I x y

def LocalImages (k : V) (P : V → Prop) (a : V) (G : V → V → V → Prop) :=
  ∀ t ≤ k, IsSemiformula ℒₛₑₜ 2 t → ∀ I, OldArgs P a I → IsFunction (interp P 1) G t I →
    ∀ X, interp P 0 X a → OldWitnesses P a G t I X →
      (∃ b, interp P 0 b a ∧ Covers (interp P 1) G t I X b) ∧ HasImage (interp P 1) G t I X

theorem graph_costs (k : V) : ∃ N ≥ k+1, ∀ t ≤ k, EnoughFor t N := by
  obtain ⟨b,bound⟩ := bounded_image (enough_for_def (V := V)) (k+1) (fun t _ => enough_for t)
  refine ⟨k+1+b,le_self_add,?_⟩
  intro t ht
  obtain ⟨y,hy,h⟩ := bound t (lt_succ_iff_le.mpr ht)
  exact h.weaken (hy.le.trans le_add_self)

def goodGraph (K : Templates V) (T t : V) := qqAnd (K.good 2) (lookup T (flipArgs t) 2)

theorem graph_codes (K : Templates V) (T k : V) : ∃ L, ∀ t ≤ k, goodGraph K T t ≤ L := by
  have ar : ℒₒᵣ-relation[V] (fun t v => v = goodGraph K T t) := by
    have : ℒₒᵣ-function₂[V] qqAnd := FFL.FirstOrder.Defined.to_definable ⟨qqAnd_defined.df⟩
    have : ℒₒᵣ-function₂[V] (subst ℒₛₑₜ) :=
      FFL.FirstOrder.Defined.to_definable ⟨(subst.defined (L := ℒₛₑₜ) (V := V)).df⟩
    unfold goodGraph lookup flipArgs
    definability
  obtain ⟨b,bound⟩ := bounded_image ar (k+1) (fun _ _ => ⟨_,rfl⟩)
  refine ⟨b,?_⟩
  intro t ht
  obtain ⟨_,small,rfl⟩ := bound t (lt_succ_iff_le.mpr ht)
  exact small.le

theorem good_graph_iff (tab : K.Built N (N+1) T) (sat : Compositional M P)
    (truth : Truth N (interp P 1) (evalAt T P)) (sf : IsSemiformula ℒₛₑₜ 2 t)
    (cost : EnoughFor t N) (bd : goodGraph K T t+2 ≤ M) (I x y : V) :
    P ⟪goodGraph K T t,2,prepend y (prepend x I)⟫ ↔
      Good (interp P 1) y ∧ Graph (evalAt T P) t I x y := by
  have h := tab.form (flip_form sf) cost.2.1
  have g := K.rg 2
  unfold goodGraph at bd ⊢
  rw [sat.booleans.conj _ _ _ _ bd g.1 h,g.2 _ _ sat (subBudget bd (by simp))]
  dsimp only
  rw [hd_addr]
  exact and_congr Iff.rfl (truth.flip sf cost.1 cost.2.1 x y I)

theorem local_images (tab : K.Built N (N+1) T) (sat : Compositional M P)
    (model : Model N (interp P 1) (evalAt T P)) (cut : Cuts (interp P 1) (Good (interp P 1)))
    (costs : ∀ t ≤ k, EnoughFor t N) (codes : ∀ t ≤ k, goodGraph K T t ≤ l)
    (large : l+2 ≤ M) (collect : RawCollection l P a) :
    LocalImages k P a (evalAt T P) := by
  intro t ht sf I args fn X old total
  have cost := costs t ht
  have form : IsSemiformula ℒₛₑₜ 2 (goodGraph K T t) :=
    IsSemiformula.and.mpr ⟨(K.rg 2).1,tab.form (flip_form sf) cost.2.1⟩
  have read := good_graph_iff tab sat model.truth sf cost
    ((add_le_add (codes t ht) le_rfl).trans large) I
  have input (x) (hx : interp P 1 x X) :
      ∃ y, interp P 0 y a ∧ P ⟪goodGraph K T t,2,prepend y (prepend x I)⟫ := by
    obtain ⟨y,hy,hit⟩ := total x hx
    exact ⟨y,hy,(read x y).mpr hit⟩
  obtain ⟨b,hb,all⟩ := collect _ (codes t ht) form I X args old input
  have cov : Covers (interp P 1) (evalAt T P) t I X b := by
    intro x hx
    obtain ⟨y,hy,hit⟩ := all x hx
    exact ⟨y,hy,(read x y).mp hit⟩
  exact ⟨⟨b,hb,cov⟩,model.filter_image sf cost.1 cost.2.2.2.2.2 fn cut cov⟩

end Profile.Matrix

namespace Profile.Bottom

theorem model_with_local_images (f : V↓[ℒₒᵣ] ⊧ F) (k s : V) :
    ∃ N ≥ k+1, ∃ a, ∃ P : V → Prop, ∃ G : V → V → V → Prop,
      ArithmeticModel N s a P G ∧ Regions P s (s+1) (s+1+1) ∧
      Matrix.LocalImages k P (s+1) G := by
  obtain ⟨N,hN,costs⟩ := Matrix.graph_costs k
  obtain ⟨K⟩ := Matrix.templates_exist (V := V)
  obtain ⟨T,tab⟩ := K.table N
  obtain ⟨L,codes⟩ := Matrix.graph_codes K T k
  obtain ⟨B,_,budget⟩ := common_budget L
  let extra := B+(rangeCode+(1+1))+(L+2)
  obtain ⟨a,P,A,M,hM,data,sat⟩ := arithmetic_from_table f s extra tab
  obtain ⟨top,D,size,real⟩ := data.selected
  have rows := real.range_rows sat size Wire.has_forward data.room top
    (le_add_self.trans (le_self_add.trans hM))
  have bounds := data.agreement.bounded sat data.regions (k := L)
    (fun u hu => (budget u hu).trans (le_self_add.trans (le_self_add.trans hM)))
  exact ⟨N,hN,a,P,_,A,data.regions,Matrix.local_images tab sat A.model data.filter costs codes
    (le_add_self.trans hM) (rows.collect bounds)⟩

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
