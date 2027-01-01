module

public import Cardinals.Triples.SavedSource

/-!
# The public fields depend only on the exposed six-point column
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
namespace SavedRecord
open Records OnePair ArithmeticRecord
variable {w B H h x y z u v a p q i j r s f g c b X Y S T U A O W Z m n k : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w}
namespace Job
variable (P : Job V)

theorem top (x p : V) : π₁ (P.layout.template x p) = atPos P.D.t (face p) 5 := by
  simp only [Layout.template,layout,src,pi₁_pair]

theorem table (x p : V) : data (P.layout.template x p) = P.obs x p := by
  simp only [data,Layout.template,layout,src,pi₂_pair,pi₁_pair]

theorem address (x p : V) : boundary (P.layout.template x p) = π₁ (face p) := by
  apply field_eq
  have eq (z : V) : ⟪(4 : V),z⟫ ∈ P.obs x p ↔ z = π₁ (face p) := by
    rw [P.metadata (i := ⟪(4 : V),z⟫) (by rw [pi₁_pair])]
    norm_num [pair_ext_iff]
  rw [Sole,P.table]
  exact ⟨(eq _).mpr rfl,fun z => (eq z).mp⟩

theorem origin (x p : V) : Sole (P.layout.template x p) 5 (atPos P.D.t (face p) 0) := by
  have eq (z : V) : ⟪(5 : V),z⟫ ∈ P.obs x p ↔ z = atPos P.D.t (face p) 0 := by
    rw [P.metadata (i := ⟪(5 : V),z⟫) (by rw [pi₁_pair]; exact Syntax.lt4.le)]
    norm_num [pair_ext_iff]
  rw [Sole,P.table]
  exact ⟨(eq _).mpr rfl,fun z => (eq z).mp⟩

theorem stored_spine (x p : V) : Sole (P.layout.template x p) 6 (π₂ (face p)) := by
  have eq (z : V) : ⟪(6 : V),z⟫ ∈ P.obs x p ↔ z = π₂ (face p) := by
    rw [P.metadata (i := ⟪(6 : V),z⟫) (by rw [pi₁_pair,show (6 : V) = 4+2 by norm_num]; exact le_self_add)]
    norm_num [pair_ext_iff]
  rw [Sole,P.table]
  exact ⟨(eq _).mpr rfl,fun z => (eq z).mp⟩

theorem fits (ok : Active P.D.t x (face p)) (S : V) (hi : 4 ≤ π₁ i) (hit : i ∈ data (P.layout.template x p)) :
    i ≤ cap (size P.D.w S) := by
  have big : carrier P.D.w ≤ size P.D.w S := le_self_add.trans le_self_add
  have tags : (16 : V) ≤ size P.D.w S := by unfold size; rw [add_comm]; exact le_self_add
  have body : π₂ (face p) ≤ size P.D.w S := by
    have bound : π₂ (face p) ≤ reserveSpine P.D.w := clean_le ok.1.1.2.1.2
    unfold size
    rw [add_comm S,add_comm (carrier P.D.w)]
    exact bound.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have pairBound (j u : V) (hj : j ≤ 16) (hu : u ≤ size P.D.w S) :
      ⟪j,u⟫ ≤ cap (size P.D.w S) :=
    pair_le_pair (hj.trans tags) (hu.trans (le_pair_left _ _))
  rw [P.table,P.metadata hi] at hit
  rcases hit with rfl|rfl|rfl
  · exact pairBound _ _ (by rw [show (16 : V) = 4+12 by norm_num]; exact le_self_add)
      ((lt_of_mem ok.1.1.2.1.1).le.trans big)
  · exact pairBound _ _ (by rw [show (16 : V) = 5+11 by norm_num]; exact le_self_add)
      ((lt_of_mem (point P.D.t (π₂ (face p)) 0).property).le.trans big)
  exact pairBound _ _ (by rw [show (16 : V) = 6+10 by norm_num]; exact le_self_add) body

end Job
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
