module

public import Cardinals.Triples.RetainModel

/-!
# Carry a bound command or a concrete witness through installation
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

variable {P P' E G : V} {K : Slots A.t (point A.t A.B A.H)}

theorem retain_choice (extra : Added A D b P m T E c n q U P' G)
    (av : Available A.t A.H A.h A.B T) (input : readyAt A D T n q)
    (C : RankTest ((par A D n).prod K) r) (small : r < A.h)
    (choice : (Premises.bind C).command.holds T q ∨ ∃ z, (Premises.bind C).sat T q z) :
    (Premises.bind C).command.holds U (tupleOf G m) ∨
      ∃ z, (Premises.bind C).sat U (tupleOf G m) z := by
  rw [extra.params]
  rcases choice with no | ⟨z,ok,yes⟩
  · exact .inl ((Premises.bind C).command.pass extra.edge (lt_iff_succ_le.mp small)
      av.start input.1 no)
  have good := ((par A D n).prod_valid K (point A.t T 0) q z).mpr ⟨input.1,ok⟩
  have hit := C.pass extra.edge small.le av.start good yes
  rw [Slots.prod_extend] at hit
  exact .inr ⟨_,K.extend_valid ok (A.t.table.le_of_lt (extra.edge.sep zero_le zero_le))
    extra.edge.target.start,hit⟩

/-- The command concerns the same parameters as the pending record. Q
can enforce additional requirements on those parameters. -/
theorem decide_and_extend (bank : Ordered A N D b) (baseCol : Column A.t A.H A.B)
    (av : Available A.t A.H A.h A.B T) (old : Ledger A D b P m T E) (lo : TopsBelow A m T E)
    (chain : Chain A.t A.h (insertLength A.h l+1+insertLength A.h l) T B)
    (ok : allowedCode N c n) (input : readyAt A D T n q)
    (Q : RankTest (par A D n) A.h) (seen : Q.holds T q)
    (C : RankTest ((par A D n).prod K) r) (small : r < A.h) :
    ∃ (g : Word A) (X J U P' G W Z Y : V),
      (Edge A.t A.h T X ∧ g.fn = id ∨ g.Sends A.h T X) ∧
      Ledger A D b P m X J ∧ Carries A D P m T E X J g ∧
      Added A D b P m X J c n ((par A D n).push g (point A.t T 0) (point A.t X 0) q) U P' G ∧
      Q.holds U (tupleOf G m) ∧
      ((Premises.bind C).command.holds U (tupleOf G m) ∨
        ∃ z, (Premises.bind C).sat U (tupleOf G m) z) ∧
      Chain A.t A.h (cost A.h+1) U W ∧ Chain A.t A.h (cost A.h+1) W Z ∧
      Chain A.t A.h l Z Y := by
  let side := Q.both ((qual A D n).raise A.high)
  have ready : side.holds T q := ⟨seen,input.2⟩
  have choice : ∃ (g : Word A) (X J Y : V),
      (Edge A.t A.h T X ∧ g.fn = id ∨ g.Sends A.h T X) ∧
      Available A.t A.H A.h A.B X ∧ Chain A.t A.h (insertLength A.h l) X Y ∧
      Ledger A D b P m X J ∧ Carries A D P m T E X J g ∧
      (let u := (par A D n).push g (point A.t T 0) (point A.t X 0) q
       readyAt A D X n u ∧ Q.holds X u ∧
         ((Premises.bind C).command.holds X u ∨ ∃ z, (Premises.bind C).sat X u z)) := by
    rcases ledger_decide A old baseCol av chain side input.1 ready (Premises.bind C) small with
      ⟨X,J,edge,live,rest,saved,moved,valid,full,no⟩ |
      ⟨g,X,Y,J,z,live,rest,sent,saved,moved,valid,full,hit⟩
    · exact ⟨.unit _ _,X,J,B,.inl ⟨edge,Action.unit_fn _ _⟩,live,rest,saved,moved,
        ⟨valid,full.2⟩,full.1,.inl no⟩
    exact ⟨g,X,J,Y,.inr sent,live,rest,saved,moved,⟨valid,full.2⟩,full.1,.inr ⟨z,hit⟩⟩
  obtain ⟨g,X,J,Y,how,live,rest,saved,moved,valid,full,result⟩ := choice
  have le : A.t.table.le (g.fn (point A.t T 0)) (point A.t X 0) := by
    rcases how with ⟨edge,eq⟩ | sent
    · rw [eq]
      exact A.t.table.le_of_lt (edge.sep zero_le zero_le)
    exact (sent 0 zero_le).1
  have prev := earlier_move A old lo moved le live.edge.target
  obtain ⟨U,P',G,W,Z,extra,path,tail,spare⟩ :=
    extend_ledger A bank baseCol live saved prev rest ok valid
  refine ⟨g,X,J,U,P',G,W,Z,Y,how,saved,moved,extra,?_,
    retain_choice A extra live valid C small result,path,tail,spare⟩
  rw [extra.params]
  exact Q.pass extra.edge le_rfl live.start valid.1 full

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
