module

public import Cardinals.Triples.RecordFlags

/-!
# The two bits preserve the source laws at tied times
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

def source : Source V where
  ok := M.src.ok
  move := M.src.move
  view x p := ⟪π₁ (M.src.view x p),M.write x p⟫
  ok_def := M.src.ok_def
  move_def := M.src.move_def
  view_def := by
    have := M.write_def
    have := M.src.view_def
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₂.comp (F := M.src.view) <;> infer_instance
    apply DefinableFunction₂.comp (F := M.write) <;> infer_instance

theorem store_peer (P : RankTest M.dom r) (hx : x ∈ carrier w) (hy : y ∈ carrier w)
    (eq : level w x y) (p : V) : M.store P y p ↔ M.store P x p := by
  have low (i : V) : leq w x (coord t i k) ↔ leq w y (coord t i k) :=
    ⟨before_trans t hy hx (point t i k).property eq.2,
      before_trans t hx hy (point t i k).property eq.1⟩
  unfold store rawBit
  unfold leq at low
  simp only [dom,headers,low]

theorem built_laws : M.source.Laws w where
  legal := by
    intro x p ok
    change x ∈ carrier w ∧ π₁ ⟪π₁ (M.src.view x p),M.write x p⟫ ∈ carrier w
    rw [pi₁_pair]
    exact M.laws.legal ok
  peer := by
    intro x p y ok hy eq
    have hx := (M.laws.legal ok).1
    obtain ⟨ready,same⟩ := M.laws.peer ok hy eq
    have f : M.one y p ↔ M.one x p := M.store_peer _ hx hy eq p
    have g : M.two y p ↔ M.two x p := M.store_peer _ hx hy eq p
    have dataEq : M.write y p = M.write x p := by
      apply mem_ext
      intro i
      simp only [M.written,entry,f,g,same]
    refine ⟨ready,?_⟩
    change ⟪π₁ (M.src.view y p),M.write y p⟫ = ⟪π₁ (M.src.view x p),M.write x p⟫
    rw [same,dataEq]
  image := M.laws.image
  still := M.laws.still
  fixed := M.laws.fixed
  compose := M.laws.compose

end Plan
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
