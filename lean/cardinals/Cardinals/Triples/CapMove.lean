module

public import Cardinals.Triples.CapSupply
public import Cardinals.Triples.NamedMove

/-!
# Transporting the marker pair through the two moves of the selection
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

namespace Window
variable {s C J I P Q E G R L O : V}

variable {g f₀ : Word A}

def Paired (T a d : V) :=
  ∃ S O U p, ∃ f : Word A, Layout A S O U T T 0 p f ∧
    a = A.L.extend (point A.t O 0) (point A.t T 0) p ∧
    d = A.L.push f (point A.t O 0) (point A.t T 0) p

theorem next_mark (marked : Marks A T S a) (go : Named.Move A T X g)
    (sent : g.Sends A.h S Y) :
    Marks A X Y (A.L.push g (point A.t T 0) (point A.t X 0) a) := by
  have live := go.dst.edge.target.start
  have sh := Cell.shape_of A.t 5 A.B A.H A.hb (plain V) A.h marked.1.1 marked.2.1
  have pos := mt (Cell.is_base A.t 5 A.B A.H A.hb (plain V) A.h marked.1.1 g go.le live).mp marked.2.1
  have shift := Cell.Shape.push A.t 5 A.hb sh g go.le live
  refine ⟨go.label marked.1,pos,?_⟩
  intro i hi
  exact A.t.table.tie_trans
    (A.t.table.tie_symm (sent i (hi.trans ((lt_add_one _).le.trans A.high))))
    (A.t.table.tie_trans (g.map.tie (marked.2.2 i hi)) (shift i hi))

theorem along (L : Layout A S O U T W l p f₀) (step : Edge A.t A.h T X) :
    Paired A X
      (A.L.extend (point A.t T 0) (point A.t X 0) (A.L.extend (point A.t O 0) (point A.t T 0) p))
      (A.L.extend (point A.t T 0) (point A.t X 0) (A.L.push f₀ (point A.t O 0) (point A.t T 0) p)) := by
  let g : Word A := .unit _ _
  have av := L.av.next (L.first.trans L.start)
  have go : Named.Move A T X g := ⟨av,av.next step,.inl ⟨step,rfl⟩⟩
  have same (Y : V) : g.Sends A.h Y Y := by
    intro i _
    rw [show g.fn _ = _ from Action.unit_apply _ _ _]
    exact A.t.table.tie_refl _
  have sm := next_mark A L.small go (same S)
  have lg := next_mark A L.large go (same O)
  have vt := step.source.start
  have vx := step.target.start
  have tx := A.t.table.le_of_lt (step.sep zero_le zero_le)
  have ot := A.t.table.le_of_lt (L.start.sep zero_le zero_le)
  have ft := A.t.table.le_trans (L.sends 0 zero_le).1
    (A.t.table.le_of_lt (L.other.sep zero_le zero_le))
  have h₁ := A.L.extend_push g L.valid (y := point A.t T 0) (by simpa [g] using ot) vt tx vx
  have h₂ := A.L.extend_push f₀ L.valid ft vt tx vx
  change Marks A X S (A.L.extend _ _ (A.L.push g _ _ _)) at sm
  change Marks A X O (A.L.extend _ _ (A.L.push f₀ _ _ _)) at lg
  rw [h₁] at sm
  rw [h₂] at lg
  exact ⟨S,O,U,p,f₀,⟨L.base,L.av,L.first,L.start.trans step,L.other.trans step,L.fixed,
    L.sends,L.valid,sm,lg,.nil step.target⟩,h₁,h₂⟩

end Window
end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
