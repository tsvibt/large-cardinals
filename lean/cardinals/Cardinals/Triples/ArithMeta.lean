module

public import Cardinals.Triples.ArithSource

/-!
# The record stores its boundary, origin and spine within the pool bound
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
namespace ArithmeticRecord
open Records OnePair
variable {w B H h x y z u v a p q i j r s f g c b X Y S T U A : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w}
namespace Trial
variable (D : Trial V)

theorem top (x p : V) : π₁ (D.layout.template x p) = atPos D.t p 5 := by
  simp only [Layout.template,layout,src,pi₁_pair]

theorem table (x p : V) : data (D.layout.template x p) = D.obs x p := by
  simp only [data,Layout.template,layout,src,pi₂_pair,pi₁_pair]

theorem address (x p : V) : boundary (D.layout.template x p) = π₁ p := by
  apply field_eq
  have eq (z : V) : ⟪(4 : V),z⟫ ∈ D.obs x p ↔ z = π₁ p := by
    rw [D.metadata (i := ⟪(4 : V),z⟫) (by rw [pi₁_pair])]
    norm_num [pair_ext_iff]
  rw [Sole,D.table]
  exact ⟨(eq _).mpr rfl,fun z => (eq z).mp⟩

theorem origin (x p : V) : Sole (D.layout.template x p) 5 (atPos D.t p 0) := by
  have eq (z : V) : ⟪(5 : V),z⟫ ∈ D.obs x p ↔ z = atPos D.t p 0 := by
    rw [D.metadata (i := ⟪(5 : V),z⟫) (by rw [pi₁_pair]; exact Syntax.lt4.le)]
    norm_num [pair_ext_iff]
  rw [Sole,D.table]
  exact ⟨(eq _).mpr rfl,fun z => (eq z).mp⟩

theorem spine (x p : V) : Sole (D.layout.template x p) 6 (π₂ p) := by
  have eq (z : V) : ⟪(6 : V),z⟫ ∈ D.obs x p ↔ z = π₂ p := by
    rw [D.metadata (i := ⟪(6 : V),z⟫) (by rw [pi₁_pair,show (6 : V) = 4+2 by norm_num]; exact le_self_add)]
    norm_num [pair_ext_iff]
  rw [Sole,D.table]
  exact ⟨(eq _).mpr rfl,fun z => (eq z).mp⟩

theorem fits (ok : Active D.t x p) (S : V) (hi : 4 ≤ π₁ i) (hit : i ∈ data (D.layout.template x p)) :
    i ≤ cap (size D.w S) := by
  have big : carrier D.w ≤ size D.w S := le_self_add.trans le_self_add
  have tags : (16 : V) ≤ size D.w S := by unfold size; rw [add_comm]; exact le_self_add
  have body : π₂ p ≤ size D.w S := by
    have bound : π₂ p ≤ reserveSpine D.w := clean_le ok.1.1.2.1.2
    unfold size
    rw [add_comm S,add_comm (carrier D.w)]
    exact bound.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have pairBound (j u : V) (hj : j ≤ 16) (hu : u ≤ size D.w S) :
      ⟪j,u⟫ ≤ cap (size D.w S) :=
    pair_le_pair (hj.trans tags) (hu.trans (le_pair_left _ _))
  rw [D.table,D.metadata hi] at hit
  rcases hit with rfl|rfl|rfl
  · exact pairBound _ _ (by rw [show (16 : V) = 4+12 by norm_num]; exact le_self_add)
      ((lt_of_mem ok.1.1.2.1.1).le.trans big)
  · exact pairBound _ _ (by rw [show (16 : V) = 5+11 by norm_num]; exact le_self_add)
      ((lt_of_mem (point D.t (π₂ p) 0).property).le.trans big)
  exact pairBound _ _ (by rw [show (16 : V) = 6+10 by norm_num]; exact le_self_add) body


end Trial

end ArithmeticRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
