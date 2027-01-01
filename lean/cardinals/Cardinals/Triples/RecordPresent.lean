module

public import Cardinals.Triples.RecordViews

/-!
# A proposed code and its unflagged view agree on every ordinary field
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

def Shows (x p a : V) := LabelsPA.present a = M.source.view x p

theorem split (e : M.Shows x p a) :
    π₁ a = π₁ (M.template x p) ∧ data a = M.write x p := by
  rw [M.top]
  change ⟪π₁ a,data a⟫ = ⟪π₁ (M.src.view x p),M.write x p⟫ at e
  exact pair_ext_iff.mp e

theorem bit0 (e : M.Shows x p a) : Flagged 0 a ↔ M.one x p := by
  rw [Flagged,(M.split e).2,M.written]
  have lt : (0 : V) < 2 := _root_.zero_lt_one.trans Ground.one_lt_two
  simp [entry,pair_ext_iff,lt.not_ge]

theorem bit1 (e : M.Shows x p a) : Flagged 1 a ↔ M.two x p := by
  rw [Flagged,(M.split e).2,M.written]
  simp [entry,pair_ext_iff,(Ground.one_lt_two (V := V)).not_ge]

theorem unchanged (e : M.Shows x p a) {i : V} (big : 2 ≤ π₁ i) :
    i ∈ data a ↔ i ∈ data (M.template x p) := by
  rw [(M.split e).2,M.written,M.obs]
  have ne0 : i ≠ ⟪(0 : V),(0 : V)⟫ := by
    intro eq
    rw [eq,pi₁_pair] at big
    exact (_root_.zero_lt_one.trans Ground.one_lt_two).not_ge big
  have ne1 : i ≠ ⟪(1 : V),(0 : V)⟫ := by
    intro eq
    rw [eq,pi₁_pair] at big
    exact Ground.one_lt_two.not_ge big
  simp [entry,ne0,ne1,big]

theorem tagged (e : M.Shows x p a) {i : V} (tag : i = 2 ∨ i = 3) (z : V) :
    ⟪i,z⟫ ∈ data a ↔ ⟪i,z⟫ ∈ data (M.template x p) := by
  apply M.unchanged e
  rw [pi₁_pair]
  rcases tag with rfl|rfl
  · exact le_rfl
  exact Syntax.lt2.le

theorem unchanged_field (e : M.Shows x p a) {i : V} (big : 2 ≤ i) :
    LabelsPA.fieldAt a i = LabelsPA.fieldAt (M.template x p) i := by
  have mem (y : V) := M.unchanged e (i := ⟪i,y⟫) (by rw [pi₁_pair]; exact big)
  have same (z : V) : Sole a i z ↔ Sole (M.template x p) i z := by
    simp only [Sole,mem]
  apply field_iff.mpr
  simp only [← same]
  exact field_iff.mp rfl

theorem addr (e : M.Shows x p a) : boundary a = boundary (M.template x p) :=
  M.unchanged_field e (Syntax.lt2.trans Syntax.lt3).le

theorem outside (e : M.Shows x p a) (z : V) :
    Outside w a z ↔ Outside w (M.template x p) z := by
  rw [Outside,Outside,M.addr e]

theorem response (e : M.Shows x p a) {i : V} (tag : i = 2 ∨ i = 3) (z : V) :
    Answer w a i z ↔ Answer w (M.template x p) i z := by
  simp only [Answer,M.outside e,M.tagged e tag]

theorem spine (e : M.Shows x p a) : Cell.spine a = Cell.spine (M.template x p) := by
  apply M.unchanged_field e
  rw [show (6 : V) = 2+4 by norm_num]
  exact le_self_add

end Plan
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
