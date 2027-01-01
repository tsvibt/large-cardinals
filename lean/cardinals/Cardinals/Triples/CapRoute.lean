module

public import Cardinals.Triples.CapImage

/-!
# Following one entire assignment through a sequence of decisions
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

/-- The tuple excludes the distinguished final slot. -/
structure State (D n : V) where
  col : V
  tuple : V
  left : V
  right : V
  pair : Paired A col left right
  old : Small A col left D n tuple

namespace State
variable {A : Trial V} (s : State A D n)

theorem info : Column A.t A.H A.B ∧ Available A.t A.H A.h A.B s.col ∧
    usable A s.col s.left ∧ usable A s.col s.right := by
  obtain ⟨_,_,_,_,_,L,ea,ed⟩ := s.pair
  rw [ea,ed]
  exact ⟨L.base,L.av.next (L.first.trans L.start),L.small.1,L.large.1⟩

def arg (side : Bool) := ⟪s.tuple,if side then s.right else s.left⟫

theorem ready (side : Bool) : readyAt A D s.col (n+1) (s.arg side) := by
  have ok : usable A s.col (if side then s.right else s.left) := by
    cases side
    · exact s.info.2.2.1
    exact s.info.2.2.2
  exact ⟨append_valid A s.old.1 ok.1,append_qual A s.old.2.1 ok.2⟩

variable {g : Word A}

def move (go : Named.Move A s.col X g) : State A D n where
  col := X
  tuple := (par A D n).push g (point A.t s.col 0) (point A.t X 0) s.tuple
  left := A.L.push g (point A.t s.col 0) (point A.t X 0) s.left
  right := A.L.push g (point A.t s.col 0) (point A.t X 0) s.right
  pair := transport A s.pair go
  old := by
    have ready := go.tuple (show readyAt A D s.col n s.tuple from ⟨s.old.1,s.old.2.1⟩)
    refine ⟨ready.1,ready.2,?_⟩
    intro i hi
    have ok := (A.L.prod_valid A.L _ _ _).mpr ⟨s.old.1.2 i hi,s.info.2.2.1.1⟩
    have h := (mixed_move A _ _ _ ok g go.le go.dst.edge.target.start).mpr (s.old.2.2 i hi)
    rw [Trial.K,Slots.prod_push] at h
    unfold par
    rw [push_item _ _ _ _ _ hi]
    exact h

theorem move_arg (go : Named.Move A s.col X g) (side : Bool) :
    (s.move go).arg side =
    (par A D (n+1)).push g (point A.t s.col 0) (point A.t X 0) (s.arg side) := by
  unfold par
  rw [width_next,domain_next]
  unfold arg
  rw [Slots.prod_push]
  cases side <;> rfl

inductive Route : State A D n → State A D n → Prop where
  | step (s : State A D n) {X : V} {g : Word A} (go : Named.Move A s.col X g) :
      Route s (s.move go)
  | trans {s t v : State A D n} : Route s t → Route t v → Route s v

theorem Route.keep {s t : State A D n} (path : Route s t) (side : Bool)
    {Q : RankTest (par A D (n+1)) r} (hr : r ≤ A.h)
    (hit : Q.holds s.col (s.arg side)) : Q.holds t.col (t.arg side) := by
  induction path with
  | step s go =>
    rw [s.move_arg go]
    exact go.test Q hr (s.ready side).1 hit
  | trans _ _ ih ik => exact ik (ih hit)

end State

end Window
end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
