module

public import Cardinals.Triples.PriorBank

/-!
# Use the last two assignment slots as the fresh inputs
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 3500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace Prior
open Records OnePair ArithmeticRecord SavedRecord Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax

variable {w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {L K : Slots t (point t B H)} {R : Comparison L}

def appendPair (a : V) := ⟪⟪π₁ a,π₁ (π₂ a)⟫,π₂ (π₂ a)⟫

theorem append_def : ℒₒᵣ-function₁[V] appendPair := by
  unfold appendPair
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

def appendSlots (L : Slots t (point t B H)) (D n : V) :
    Projection ((domain L (width D n)).prod (L.prod L)) (domain L (width D (n+1+1))) where
  fn := appendPair
  defined := append_def
  valid x a ha := by
    rw [width_next,width_next,domain_next,domain_next]
    exact ((domain L (width D n)).prod L |>.prod_valid L _ _ _).mpr
      ⟨((domain L (width D n)).prod_valid L _ _ _).mpr ⟨ha.1,ha.2.1⟩,ha.2.2⟩
  push f x y a _ _ _ := by
    rw [width_next,width_next,domain_next,domain_next]
    simp only [appendPair,Cell.push_any,pi₁_pair,pi₂_pair]

theorem append_all (P : V → Prop) (h : ∀ i < width D n, P (item (π₁ a) i))
    (l : P (π₁ (π₂ a))) (rgt : P (π₂ (π₂ a))) :
    ∀ i < width D (n+1+1), P (item (appendPair a) i) := by
  rw [width_next,width_next,split_all]
  simp only [item_shift,item_zero,appendPair,pi₁_pair,pi₂_pair]
  rw [split_all]
  simp only [item_shift,item_zero,pi₁_pair,pi₂_pair]
  exact ⟨⟨h,l⟩,rgt⟩

theorem append_rel (self : ∀ x a, R.rel x a a)
    (e : (OnePair.right (domain L (width D n)) (pairs R)).rel x a d) :
    across R (width D (n+1+1)) x (appendPair a) (appendPair d) := by
  unfold across
  rw [width_next,width_next,split_all]
  simp only [item_shift,item_zero,appendPair,pi₁_pair,pi₂_pair]
  rw [split_all]
  simp only [item_shift,item_zero,pi₁_pair,pi₂_pair,e.1]
  exact ⟨⟨fun _ _ => self _ _,e.2.1⟩,e.2.2⟩

theorem append_inc {Y : Signs (domain L (width D (n+1+1))) r}
    (self : ∀ x a, R.rel x a a) (inc : Y.Increasing (listOrder R (width D (n+1+1)))) :
    ((appendSlots L D n).signs Y).Increasing (OnePair.right (domain L (width D n)) (pairs R)) := by
  let p := appendSlots L D n
  exact ⟨fun _ _ _ col ha hd e => inc.1 col (p.valid _ _ ha) (p.valid _ _ hd) (append_rel self e),
    fun _ _ _ col ha hd e => inc.2 col (p.valid _ _ ha) (p.valid _ _ hd) (append_rel self e)⟩

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
