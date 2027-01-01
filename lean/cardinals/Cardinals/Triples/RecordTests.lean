module

public import Cardinals.Triples.RecordRange

/-!
# Computing the guard from the unflagged data and earlier labels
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
namespace Records
open OnePair
variable {w B H h k x y p u v a z S U f r : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w} {d : LabelsPA.Filter V}
namespace Layout
variable (M : Layout t k B H hb d h)

open Plan

theorem template_def : ℒₒᵣ-function₂ M.template := by
  have := M.src.view_def
  unfold template
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₂.comp (F := M.src.view) <;> infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₂.comp (F := M.src.view) <;> infer_instance
  infer_instance

def inRange (S a : V) := ¬Outside w (M.template (coord t S 0) (π₁ a)) (π₂ a)

theorem inRange_def : ℒₒᵣ-relation M.inRange := by
  have := M.template_def
  unfold inRange
  apply Definable.not
  apply DefinableRel₃.comp (P := Outside)
  · infer_instance
  · apply DefinableFunction₂.comp (F := M.template)
    · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

def rangeTest (fields : M.Fields) :
    RankTest (M.dom.prod (Cell.pairs t k B H hb d h)) (1+1) where
  holds := M.inRange
  defined := M.inRange_def
  image := by
    intro S U a _ dst ok f send yes
    have eq := M.outside_iff fields ok.1 ok.2 f (send 0 zero_le).1 dst.start
    rw [prod_any]
    simp only [inRange,pi₁_pair,pi₂_pair]
    exact mt eq.mp yes
  grow := by
    intro S U a _ dst ok up yes
    have le := (up.earlier 0 (_root_.zero_lt_one.trans (lt_add_one 1))).1
    have eq := M.outside_iff fields ok.1 ok.2 (.unit t (point t B H))
      (by simpa using le) dst.start
    rw [Slots.extend,prod_any]
    simp only [inRange,pi₁_pair,pi₂_pair]
    exact mt eq.mp yes

def lowTest : RankTest (M.dom.prod (Cell.pairs t k B H hb d h)) (1+1) :=
  let R := (Ground.low t hb H B (Cell.policy t k B H hb d h)).raise (lt_add_one (1 : V)).le
  { holds := fun S a => R.holds S (π₁ (π₂ a)) ∧ R.holds S (π₂ (π₂ a))
    defined := by
      have := R.defined
      apply Definable.and
      · apply DefinableRel.comp (P := R.holds)
        · infer_instance
        apply DefinableFunction₁.comp (F := pi₁)
        apply DefinableFunction₁.comp (F := pi₂); infer_instance
      apply DefinableRel.comp (P := R.holds)
      · infer_instance
      apply DefinableFunction₁.comp (F := pi₂)
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    image := by
      intro S U a src dst ok f send yes
      rw [prod_any,prod_any]
      simp only [pi₁_pair,pi₂_pair]
      exact ⟨R.image src dst ok.2.1 f send yes.1,R.image src dst ok.2.2 f send yes.2⟩
    grow := by
      intro S U a src dst ok up yes
      rw [Slots.extend,prod_any,prod_any]
      simp only [pi₁_pair,pi₂_pair]
      exact ⟨R.grow src dst ok.2.1 up yes.1,R.grow src dst ok.2.2 up yes.2⟩ }

end Layout
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
