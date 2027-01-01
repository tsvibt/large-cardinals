module

public import Cardinals.Triples.PriorLookup

/-!
# Reusing a reading column for the next installation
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

theorem advance (first : OnTrial A N D b U T W) (start : Column A.t A.H A.B)
    (room : Chain A.t A.h (lengthFor A.h l) W Z) :
    ∃ X Y, OnTrial A N D b W X Y ∧ Chain A.t A.h (cost A.h+1+l) Y Z := by
  unfold lengthFor at room
  obtain ⟨_,one,tail⟩ := room.split
  obtain ⟨_,twoSteps,tail⟩ := tail.split
  obtain ⟨X,front,last⟩ := tail.split_add
  obtain ⟨Y,path,extra⟩ := last.split_add
  obtain ⟨_,enough',_⟩ := extra.split_add
  have old := first.2.2.1
  have into := first.2.2.2.2.2.1.edge
  exact ⟨X,Y,install A first.1 start old into one twoSteps front path enough',extra⟩

/-- The very same compiler, base and reading column are used for the next
array. Arbitrary height and residual length can be prescribed together. -/
theorem twice_in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N s floor l : V) :
    ∃ (A : Trial V) (D b U T W X Y Z r d e : V), A.rel = R ∧ floor ≤ A.h ∧
      Supported A N s D b U T W ∧ Catalog A N D b U T r ∧
      (∀ k ≤ s, A.Number T k (zget d k)) ∧
      OnTrial A N D b W X Y ∧ Catalog A N D b W X e ∧
      Chain A.t A.h (cost A.h+1+l) Y Z := by
  obtain ⟨M,D,b,U,T,W,P,eq,high,start,ok,tail⟩ :=
    reserve_in_model model R ar N s floor (fun h => lengthFor h l)
  obtain ⟨Z,space,_⟩ := tail.split_at (show lengthFor M.h l ≤ cost M.h+1+lengthFor M.h l
    from le_add_self)
  obtain ⟨X,Y,nextTrial,last⟩ := advance M ok.1 start space
  obtain ⟨r,hr⟩ := catalog M ok.1
  obtain ⟨e,he⟩ := catalog M nextTrial
  obtain ⟨d,hd⟩ := array_choice (n := s+1) (numbers_def M T)
    (fun i hi => ok.2.1 _ (lt_succ_iff_le.mp hi))
  exact ⟨M,D,b,U,T,W,X,Y,Z,r,d,e,eq,high,ok,hr,
    fun k hk => hd k (lt_succ_iff_le.mpr hk),nextTrial,he,last⟩

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
