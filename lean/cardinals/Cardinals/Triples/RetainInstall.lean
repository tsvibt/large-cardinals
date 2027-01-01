module

public import Cardinals.Triples.RetainBelow

/-!
# Install from a qualified tuple at the current column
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

namespace TrialOrder
variable (A : Trial V)

theorem put_saved (bank : Ordered A N D b) (baseCol : Column A.t A.H A.B)
    (av : Available A.t A.H A.h A.B T)
    (early : Edge A.t A.h T X) (one : Edge A.t A.h X Y) (two : Edge A.t A.h Y S)
    (front : Chain A.t A.h (frontSize A.h) S U)
    (path : Chain A.t A.h (cost A.h+1) U W) (tail : Chain A.t A.h (cost A.h+1) W Z)
    (ok : allowedCode N c n) (input : readyAt A D T n q) :
    ∃ a, Kept A D b c n U (moveOld A D T U n q) a ∧
      level A.w (coord A.t T 0) (boundary a) ∧ ¬leq A.w (coord A.t U 0) (π₁ a) := by
  obtain ⟨stage,loc⟩ := install_cut A bank baseCol av early one two front path tail
  have first := A.t.table.le_of_lt (early.sep zero_le zero_le)
  have valid := (par A D n).extend_valid input.1 first early.target.start
  have full := (qual A D n).pass early A.high av.start input.1 input.2
  obtain ⟨a,held,cut,top,src⟩ := loc c n ok.1 ok.2 _ valid full
  have edge := stage.2.2.2.2.1
  have le := A.t.table.le_of_lt (edge.sep zero_le zero_le)
  have good := (par A D n).extend_valid valid le edge.target.start
  have guard := (qual A D n).pass edge A.high stage.2.1.start valid full
  have law := durable A stage.2.2.1 good src
  have recT := held W Z path tail
  have same : moveOld A D X U n (moveOld A D T X n q) = moveOld A D T U n q :=
    (par A D n).push_extend (.unit _ _) input.1 first early.target.start
      (by simpa only [Action.unit_apply] using le) edge.target.start
  refine ⟨a,?_,cut,?_⟩
  · rw [← same]
    exact ⟨⟨good,guard⟩,⟨recT.1,recT.2.1⟩,law⟩
  intro bad
  let I := point A.t X 5
  let J := point A.t U 0
  exact edge.sep ((lt_add_one (5 : V)).le.trans A.high) zero_le
    ((A.t.rep.le J I).mp ((A.t.2.2.2 _ J.property _ (top_mem A recT.1) _ I.property).2 bad top.2))

/-- Three initial edges, the installation path, two reading paths and
the requested unused suffix. -/
def insertLength (h l : V) := (frontSize h + ((cost h+1) + ((cost h+1)+l)))+1+1+1

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
