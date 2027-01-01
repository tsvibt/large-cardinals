module

public import Cardinals.Triples.RetainInstall

/-!
# Extend a moved list by a new request while preserving old answers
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

variable {P E : V}

structure Added (D b P m T E c n q U P' G : V) : Prop where
  edge : Edge A.t A.h T U
  active : Available A.t A.H A.h A.B U
  oldCodes : ∀ i < m, zget P' i = zget P i
  moved : Carries A D P m T E U G (.unit _ _)
  current : Ledger A D b P' (m+1) U G
  below : TopsBelow A (m+1) U G
  formula : formulaOf P' m = c
  depth : depthOf P' m = n
  params : tupleOf G m = moveOld A D T U n q
  cut : level A.w (coord A.t T 0) (boundary (labelOf G m))
  includes : ∀ i < m, ¬leq A.w (boundary (labelOf G m)) (π₁ (labelOf G i))

theorem extend_ledger (bank : Ordered A N D b) (baseCol : Column A.t A.H A.B)
    (av : Available A.t A.H A.h A.B T) (old : Ledger A D b P m T E) (lo : TopsBelow A m T E)
    (chain : Chain A.t A.h (insertLength A.h l) T B)
    (ok : allowedCode N c n) (input : readyAt A D T n q) :
    ∃ U P' G W Z, Added A D b P m T E c n q U P' G ∧
      Chain A.t A.h (cost A.h+1) U W ∧ Chain A.t A.h (cost A.h+1) W Z ∧
      Chain A.t A.h l Z B := by
  unfold insertLength at chain
  obtain ⟨X,early,rest⟩ := chain.split
  obtain ⟨Y,one,rest⟩ := rest.split
  obtain ⟨S,two,rest⟩ := rest.split
  obtain ⟨U,front,rest⟩ := rest.split_add
  obtain ⟨W,path,rest⟩ := rest.split_add
  obtain ⟨Z,tail,spare⟩ := rest.split_add
  have edge := early.trans ((one.trans two).trans front.edge)
  obtain ⟨a,fresh,cut,low⟩ := put_saved A bank baseCol av early one two front path tail ok input
  obtain ⟨F,saved,moved⟩ := ledger_step A old av edge
  obtain ⟨P',G,kept,copy,code,dep,param,out⟩ := append_kept A saved fresh
  have move : Carries A D P m T E U G (.unit _ _) := by
    intro i hi
    unfold tupleOf labelOf
    rw [(copy i hi).2]
    exact moved i hi
  have past := earlier_move A old lo move
    (by rw [Action.unit_apply]; exact A.t.table.le_of_lt (edge.sep zero_le zero_le)) edge.target
  refine ⟨U,P',G,W,Z,⟨edge,av.next edge,fun _ hi => (copy _ hi).1,move,kept,?_,
    code,dep,param,?_,?_⟩,path,tail,spare⟩
  · intro i hi
    rcases (lt_succ_iff_le.mp hi).lt_or_eq with lt | rfl
    · exact past i lt
    rwa [out]
  · rwa [out]
  intro i hi
  rw [out,(move i hi).2]
  exact covered A cut fresh.2.1.1 (old i hi).2.1.1 (lo i hi) edge

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
