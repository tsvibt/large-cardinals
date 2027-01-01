module

public import Cardinals.Triples.RetainArray

/-!
# Compression preserves all the saved records and an additional test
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

variable {P E : V} {L : Slots A.t (point A.t A.B A.H)}

/-- The two residual lengths are independent. In the witness branch the
same word moves the entire list and the arguments of the command. -/
theorem ledger_decide (old : Ledger A D b P m T E)
    (baseCol : Column A.t A.H A.B) (av : Available A.t A.H A.h A.B T)
    (path : Chain A.t A.h (l+1+k) T W)
    (Q : RankTest L A.h) (ok : L.valid (point A.t T 0) a) (seen : Q.holds T a)
    (C : Premises L r) (small : r < A.h) :
    (∃ U G, Edge A.t A.h T U ∧ Available A.t A.H A.h A.B U ∧ Chain A.t A.h k U W ∧
      Ledger A D b P m U G ∧ Carries A D P m T E U G (.unit _ _) ∧
      let u := L.extend (point A.t T 0) (point A.t U 0) a
      L.valid (point A.t U 0) u ∧ Q.holds U u ∧ C.command.holds U u) ∨
    (∃ (g : Word A) (X Y G z : V), Available A.t A.H A.h A.B X ∧
      Chain A.t A.h l X Y ∧ g.Sends A.h T X ∧
      Ledger A D b P m X G ∧ Carries A D P m T E X G g ∧
      let u := L.push g (point A.t T 0) (point A.t X 0) a
      L.valid (point A.t X 0) u ∧ Q.holds X u ∧ C.sat X u z) := by
  obtain ⟨U,front,tail⟩ := path.split_add
  by_cases bad : C.Failure U (L.extend (point A.t T 0) (point A.t U 0) a)
  · obtain ⟨Z,head,last⟩ := front.unsnoc
    obtain ⟨g,z,live,hit⟩ := bad.compress ok av.start front.edge last small
    obtain ⟨X,Y,short,sent,_⟩ := head.image g.allowed.1 live
    have go := g.sends_of_image sent
    obtain ⟨G,nextList,moved⟩ := ledger_land A old front.source short.source g (.exact_image go)
    exact .inr ⟨g,X,Y,G,z,send_avail av baseCol short.source go,short,go,nextList,moved,
      L.push_valid g ok (go 0 zero_le).1 short.source.start,
      Q.image front.source short.source ok g go seen,hit X short.source go⟩
  obtain ⟨G,nextList,moved⟩ := ledger_step A old av front.edge
  exact .inl ⟨U,G,front.edge,av.next front.edge,tail,nextList,moved,
    L.extend_valid ok (A.t.table.le_of_lt (front.edge.sep zero_le zero_le)) front.target.start,
    Q.pass front.edge le_rfl av.start ok seen,bad⟩

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
