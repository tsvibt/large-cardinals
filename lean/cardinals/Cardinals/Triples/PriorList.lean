module

public import Cardinals.Triples.SavedSeparate

/-!
# Comparison on all positions of an internal assignment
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

def pairs (R : Comparison L) : Comparison (L.prod L) where
  rel x a d := R.rel x (π₁ a) (π₁ d) ∧ R.rel x (π₂ a) (π₂ d)
  move f x y a d ha hd rel xy vy := by
    simp only [Slots.push,Slots.prod,pi₁_pair,pi₂_pair]
    exact ⟨R.move f x y _ _ ha.1 hd.1 rel.1 xy vy,R.move f x y _ _ ha.2 hd.2 rel.2 xy vy⟩

def across (R : Comparison L) (n x a d : V) := ∀ i < n, R.rel x (item a i) (item d i)

theorem across_def (ar : ℒₒᵣ-relation₃ R.rel) : ℒₒᵣ-relation₄ (across R) := by
  unfold across
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply DefinableRel₃.comp (P := R.rel)
  · infer_instance
  · apply DefinableFunction₂.comp (F := item) <;> infer_instance
  apply DefinableFunction₂.comp (F := item) <;> infer_instance

def listOrder (R : Comparison L) (n : V) : Comparison (domain L n) where
  rel := across R n
  move f x y a d ha hd rel xy vy := by
    intro i hi
    rw [push_item _ _ _ _ _ hi,push_item _ _ _ _ _ hi]
    exact R.move f x y _ _ (ha.2 _ hi) (hd.2 _ hi) (rel i hi) xy vy

theorem next_order (self : ∀ x a, R.rel x a a)
    (hd : ((listOrder R n).lift L).rel x a d) : across R (n+1) x a d := by
  unfold across
  rw [split_all]
  simp only [item_shift,item_zero,hd.2]
  exact ⟨hd.1,self _ _⟩

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
