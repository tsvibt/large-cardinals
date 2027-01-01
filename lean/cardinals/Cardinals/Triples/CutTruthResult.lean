module

public import Cardinals.Triples.CutTruthInterpret

/-!
# A definable history with correct positive and negative tokens for every subformula
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.CutTruth
open Language IsMapping Code Code.Internal Bounded.Store.GroundCode

set_option maxHeartbeats 3500000

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {w a b x y i j k n r h l z p q e u v S T U W X Y Z : M}

namespace Book

variable (B : Book M) (g s : M) (R : M → M → M → Prop) (ar : ℒₒᵣ-relation₃ R)

theorem names_ar : ℒₒᵣ-predicate (B.interpret g s R).named := by
  have := (B.schedule g).selected_def s
  change ℒₒᵣ-predicate[M] (fun i => (B.schedule g).selected s ⟪g,i,0⟫)
  apply DefinablePred.comp (P := (B.schedule g).selected s)
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair) <;> infer_instance

include ar in
theorem relation_ar : ℒₒᵣ-relation₃ (B.interpret g s R).rel := by
  let J := B.schedule g
  have := J.roomDef
  have := J.selected_def s
  have := J.toTrials.fits_def
  change ℒₒᵣ-relation₃[M] (fun r i j => J.Supports s (fun v =>
    R r (zget (π₂ (π₂ v)) i) (zget (π₂ (π₂ v)) j)))
  unfold Plan.Supports
  apply Definable.exs
  apply Definable.and
  · apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
    apply DefinablePred.comp (P := J.selected s)
    infer_instance
  iterate 2 apply Definable.exs
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₃.comp (P := J.room) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel.comp (P := J.fits) <;> infer_instance
  apply DefinableRel₃.comp (P := R)
  · infer_instance
  all_goals
    apply DefinableFunction₂.comp (F := zget)
    · apply DefinableFunction₁.comp (F := pi₂)
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    infer_instance

def Correct (f : Form M) (d : ℕ) :=
  ∃ i j, B.row i = ⟨f.test R ar,d⟩ ∧ B.row j = ⟨(f.test R ar).reject,d⟩ ∧
    ∀ e, (B.Chosen g s ⟪i,e⟫ ↔ f.truth (B.interpret g s R) e) ∧
      (B.Chosen g s ⟪j,e⟫ ↔ ¬f.truth (B.interpret g s R) e)

theorem correct (hs : (B.schedule g).Open s) (guard : B.row g = ⟨Test.declares,1⟩)
    (f : Form M) (d : ℕ) (good : f.scopedAt d) (all : Form.Covers R ar B f d) :
    B.Correct g s R ar f d := by
  have pair := all _ _ (.self f d)
  obtain ⟨i,hi⟩ := pair.1
  obtain ⟨j,hj⟩ := pair.2
  refine ⟨i,j,hi,hj,?_⟩
  intro e
  have pos := (B.selected_iff g s (e := e) hs hi pair.2).trans
    (B.truth_iff g s R ar hs guard f d good all e)
  refine ⟨pos,?_,?_⟩
  · intro no yes
    exact B.incompatible g s hs (B.of_selected g s hi (pos.mpr yes))
      (B.of_selected g s hj no)
  intro no
  exact (B.decide g hs (p := ⟪i,e⟫) (q := ⟪j,e⟫)
    (fun _ op => B.alternative g hi hj op)).resolve_left (mt pos.mp no)

end Book

end Cardinals.Triples.Selection.CutTruth
end
