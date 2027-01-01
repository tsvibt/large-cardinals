module

public import Cardinals.Triples.CapRoute
public import Cardinals.Triples.NamedPolarity

/-!
# Deciding a sign while carrying both regions and every old argument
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

namespace State
variable {A : Trial V} (s : State A D n)

theorem branch (side : Bool) (Q : RankTest (par A D (n+1)) r) (rh : r < A.h)
    (path : Chain A.t A.h (k+1+k) s.col W) :
    ∃ (t : State A D n), ∃ Z, Route s t ∧ Chain A.t A.h k t.col Z ∧
      (Q.holds t.col (t.arg side) ∨ Q.K.holds t.col (t.arg side)) := by
  have av := s.info.2.1
  have ok := (s.ready side).1
  obtain ⟨U,front,tail⟩ := path.split_add
  by_cases bad : (Premises.unbound Q).Failure U ((par A D (n+1)).extend
      (point A.t s.col 0) (point A.t U 0) (s.arg side))
  · obtain ⟨Z,head,last⟩ := front.unsnoc
    obtain ⟨g,_,live,hit⟩ := bad.compress ok av.start front.edge last rh
    obtain ⟨X,Y,short,sent,_⟩ := head.image g.allowed.1 live
    have send := g.sends_of_image sent
    have go : Named.Move A s.col X g :=
      ⟨av,send_avail av s.info.1 short.source send,.inr send⟩
    refine ⟨s.move go,Y,.step s go,short,.inl ?_⟩
    rw [s.move_arg]
    exact hit X short.source send
  have go : Named.Move A s.col U (.unit _ _) := ⟨av,av.next front.edge,.inl ⟨front.edge,rfl⟩⟩
  refine ⟨s.move go,W,.step s go,tail,.inr ?_⟩
  rw [s.move_arg]
  exact bad

theorem decide (side : Bool) {Y : Signs (par A D (n+1)) r}
    (rh : r < A.h) (safe : Safe ((qual A D (n+1)).raise A.high) Y m) (cost : m ≤ k)
    (path : Chain A.t A.h (Named.twiceCost k) s.col W) :
    ∃ (t : State A D n), ∃ Z, Route s t ∧ Chain A.t A.h k t.col Z ∧
      (Y.pos.holds t.col (t.arg side) ∨ Y.neg.holds t.col (t.arg side)) := by
  obtain ⟨u,B,f,tail,yes | no⟩ := s.branch side Y.pos rh path
  · obtain ⟨Z,front,_⟩ := tail.split_at (show k ≤ k+1+k from le_add_self)
    exact ⟨u,Z,f,front,.inl yes⟩
  obtain ⟨v,Z,g,last,neg | miss⟩ := u.branch side Y.neg rh tail
  · exact ⟨v,Z,.trans f g,last,.inr neg⟩
  have past := g.keep side (Q := Y.pos.K) (lt_iff_succ_le.mp rh) no
  exact ((safe.weaken cost).dual v.info.2.1 last (v.ready side).1
    (v.ready side).2 ⟨past,miss⟩).elim

end State

end Window
end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
