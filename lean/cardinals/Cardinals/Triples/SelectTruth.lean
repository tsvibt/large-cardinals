module

public import Cardinals.Triples.SelectStart
public import Cardinals.Triples.SelectAnchors
public import Cardinals.Triples.ClauseTransfer

/-!
# Selecting one compositional predicate with a permanent pair of markers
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

variable (R : V → V → Prop) (ar : ℒₒᵣ-relation R) (N D s : V)

def cutCondition : Condition V 0 (s+1+1+1) where
  holds M _ _ F₀ := Marked M s F₀.col F₀.names
  carry := by
    intro M d b F₀ F₁ g go old
    constructor
    · intro i hi
      rw [go.names i ((lt_succ_iff_le.mpr hi).trans_le (le_self_add.trans le_self_add))]
      exact Common.transport M (old.1 i hi) g go.move.le go.move.dst.edge.target.start
    rw [go.names _ ((lt_add_one (s+1)).trans (lt_add_one _)),go.names _ (lt_add_one _)]
    exact ⟨Window.transport M old.2.1 go.move,Window.move_gap M old.2.1 old.2.2 go.move⟩

def cutTest : Test R ar N D (cutCondition s) where
  check o _ T _ I := numerals s o T I ∧ anchored o T (zget I (s+1)) (zget I (s+1+1)) ∧
    Window.Gap (worldOf o) (zget I (s+1))
  defined := by
    apply Definable.and
    · apply DefinableRel₄.comp (P := numerals) <;> infer_instance
    apply Definable.and
    · apply DefinableRel₄.comp (P := anchored)
      · infer_instance
      · infer_instance
      all_goals apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    apply DefinableRel.comp (P := Window.Gap)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  correct := by
    intro o t hb hi b T G E I _
    rw [numerals_iff R ar s t hb hi,anchored_iff R ar t hb hi]
    rfl

theorem cut_open (model : V↓[ℒₒᵣ] ⊧ F) (size : Enough D N) :
    Open R N (restrict R ar N D (cutCondition s)) := by
  intro floor k
  obtain ⟨M,b,F₀,Y,run,marks,high,path⟩ := marked_path R ar N D s model size floor k
  exact ⟨M,D,b,F₀,Y,⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,
    run.names,run.seen.1,marks⟩,high,path⟩

theorem cut_truth (model : V↓[ℒₒᵣ] ⊧ F) (size : Enough D N) (room : probesFit N) :
    ∃ P : V → Prop, Realized R ar N D (cutCondition s) P ∧ Compositional N P := by
  obtain ⟨v,act⟩ := start_active (cutTest R ar N D s) size (cut_open R ar N D s model size)
  have pos : 0 < s+1+1+1 := zero_le.trans_lt (lt_add_one _)
  obtain ⟨P,real,sat,_⟩ := act.complete_model pos room
  exact ⟨P,real,sat⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
