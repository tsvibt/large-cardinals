module

public import Cardinals.Triples.PriorGuard

/-!
# Pass direct signs through the eligibility guard on fully qualified inputs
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
    {t : Valid false (graph w) (unit w) (carrier w)}
    {L K : Slots t (point t B H)} {R : Comparison L}

theorem under_guard {Y : Signs L r} {E : RankTest L r}
    (col : Column t (r+1+1) T) (ha : L.valid (point t T 0) a) (gate : E.holds T a) :
    (Y.pos.holds T a → (Y.guarded E).pos.holds T a) ∧
    (Y.neg.holds T a → (Y.guarded E).neg.holds T a) := by
  have hi := (lt_add_one (r+1)).le
  have lo := (lt_add_one r).le.trans hi
  constructor
  · rintro yes ⟨j,U,_,dst,send,deny⟩
    have v := L.push_valid j ha (send 0 zero_le).1 dst.start
    have hit := (E.both Y.pos).image (col.truncate lo) (dst.truncate lo) ha j
      (send.mono lo) ⟨gate,yes⟩
    exact (E.both Y.pos).conflict (dst.truncate hi) v deny hit
  rintro no ⟨j,U,_,dst,send,_,deny⟩
  have v := L.push_valid j ha (send 0 zero_le).1 dst.start
  have hit := Y.neg.image (col.truncate lo) (dst.truncate lo) ha j (send.mono lo) no
  exact Y.neg.conflict (dst.truncate hi) v deny hit

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
