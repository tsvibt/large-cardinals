module

public import Cardinals.Triples.RecordMeaning

/-!
# The header comparison is forced by local rollback

Compare the two tests on the same input and the guard in both
directions. Intersect this comparison over all future slots.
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
namespace Plan
variable (M : Plan t k B H hb d h)

def AtTime (x p u : V) :=
  ∀ S, Column t (1+1) S → coord t S 0 = x → ∀ z, (Cell.pairs t k B H hb d h).valid x z →
    (M.guard.holds S ⟪p,z⟫ ↔ M.guard.holds S ⟪u,z⟫) ∧
    (M.pos.holds S ⟪p,z⟫ → M.pos.holds S ⟪u,z⟫) ∧
    (M.neg.holds S ⟪p,z⟫ → M.neg.holds S ⟪u,z⟫)

def order := allSlots M.dom M.AtTime

theorem compare_now (col : Column t (1+1) S)
    (hp : M.dom.valid (point t S 0) p) (hu : M.dom.valid (point t S 0) u)
    (rel : M.order.rel (point t S 0) p u)
    (hz : (Cell.pairs t k B H hb d h).valid (point t S 0) z) :
    (M.guard.holds S ⟪p,z⟫ ↔ M.guard.holds S ⟪u,z⟫) ∧
    (M.pos.holds S ⟪p,z⟫ → M.pos.holds S ⟪u,z⟫) ∧
    (M.neg.holds S ⟪p,z⟫ → M.neg.holds S ⟪u,z⟫) :=
  allSlots_here M.dom M.AtTime hp hu col.start rel S col rfl z hz

theorem guard_up : M.guard.Increasing (M.order.lift (Cell.pairs t k B H hb d h)) := by
  intro S a b col ha hb' rel yes
  have eq : π₂ a = π₂ b := rel.2
  have equiv := (M.compare_now col ha.1 hb'.1 rel.1 ha.2).1
  rw [pair_unpair,eq,pair_unpair] at equiv
  exact equiv.mp yes

theorem guard_down : M.guard.Increasing (M.order.lift (Cell.pairs t k B H hb d h)).reverse := by
  intro S a b col ha hb' rel yes
  have eq : π₂ b = π₂ a := rel.2
  have equiv := (M.compare_now col hb'.1 ha.1 rel.1 hb'.2).1
  rw [pair_unpair,eq,pair_unpair] at equiv
  exact equiv.mpr yes

theorem pos_up : M.pos.Increasing (M.order.lift (Cell.pairs t k B H hb d h)) := by
  intro S a b col ha hb' rel yes
  have eq : π₂ a = π₂ b := rel.2
  have imp := (M.compare_now col ha.1 hb'.1 rel.1 ha.2).2.1
  rw [pair_unpair,eq,pair_unpair] at imp
  exact imp yes

theorem neg_up : M.neg.Increasing (M.order.lift (Cell.pairs t k B H hb d h)) := by
  intro S a b col ha hb' rel yes
  have eq : π₂ a = π₂ b := rel.2
  have imp := (M.compare_now col ha.1 hb'.1 rel.1 ha.2).2.2
  rw [pair_unpair,eq,pair_unpair] at imp
  exact imp yes

end Plan
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
