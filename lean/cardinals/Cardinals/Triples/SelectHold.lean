module

public import Cardinals.Triples.SelectInstall
public import Cardinals.Triples.SelectCompare

/-!
# Keeping the intermediate record during selection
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

/-- The new name at s is a true record. The indices i and j refer to
the reflected bound and the larger marker respectively. -/
def rangeCondition (m : V) (hi : i < s) (hj : j < s) : Condition V m (s+1) where
  holds A D b F₀ :=
    usable A F₀.col (zget F₀.names i) ∧ usable A F₀.col (zget F₀.names j) ∧
    Window.Encloses A.w (zget F₀.names i) (zget F₀.names s) ∧
    Window.inside A.w (zget F₀.names s) (zget F₀.names j) ∧
    ∃ q, Kept A D b qqVerum 0 F₀.col q (zget F₀.names s)
  carry := by
    intro A D b F₀ F₁ g go old
    obtain ⟨vi,vj,encl,inside',q,held⟩ := old
    rw [go.names i (hi.trans (lt_add_one s)),go.names j (hj.trans (lt_add_one s)),
      go.names s (lt_add_one s)]
    have vr := held.2.1.1
    refine ⟨go.move.label vi,go.move.label vj,Window.move_encloses A vi.1 vr encl go.move,
      (Window.inside_move A vr vj.1 g go.move.le go.move.dst.edge.target.start).mpr inside',?_⟩
    rcases go.move.how with ⟨e,rfl⟩|sent
    · exact ⟨_,kept_step A held go.move.src e⟩
    exact ⟨_,kept_land A held go.move.src.edge.target go.move.dst.edge.target g (.exact_image sent)⟩

def rangeTest {R : V → V → Prop} (ar : ℒₒᵣ-relation R) (N D m : V)
    (hi : i < s) (hj : j < s) : Test R ar N D (rangeCondition m hi hj) where
  check o b T _ I :=
    eligible o T (zget I i) ∧ eligible o T (zget I j) ∧
    Window.Encloses (worldOf o) (zget I i) (zget I s) ∧
    Window.inside (worldOf o) (zget I s) (zget I j) ∧
    ∃ q, kept D o b ⟪qqVerum,(0 : V)⟫ T ⟪q,zget I s⟫
  defined := by
    iterate 2
      apply Definable.and
      · apply DefinableRel₃.comp (P := eligible)
        · infer_instance
        · infer_instance
        apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    apply Definable.and
    · apply DefinableRel₃.comp (P := Window.Encloses)
      · apply DefinableFunction₁.comp (F := worldOf); infer_instance
      all_goals apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    apply Definable.and
    · apply DefinableRel₃.comp (P := Window.inside)
      · apply DefinableFunction₁.comp (F := worldOf); infer_instance
      all_goals apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    apply Definable.exs
    apply DefinableRel₅.comp (P := kept D)
    · infer_instance
    · infer_instance
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  correct := by
    intro o t hb high b T G E I _
    simp only [eligible_iff R ar t hb high,kept_iff R ar t hb high]
    rfl

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
