module

public import Cardinals.Triples.CapConflict
public import Cardinals.Triples.ClauseOrientation

/-!
# Opposite compiled signs cannot occur across the two cutoffs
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

variable {j₀ : Action A.t (point A.t A.B A.H)}

/-- Incompatibility in both directions. A partial reading need not yet
have decided either sign. -/
def Compatible (b c n T u a d : V) :=
  (bitAt b 11 ⟪c,n+1,T,u,a⟫ → bitAt b 12 ⟪c,n+1,T,u,d⟫ → False) ∧
  (bitAt b 12 ⟪c,n+1,T,u,a⟫ → bitAt b 11 ⟪c,n+1,T,u,d⟫ → False)

theorem compare (bank : Ordered A N D b) (L : Layout A S O U T W l p j₀)
    (old : Small A T (A.L.extend (point A.t O 0) (point A.t T 0) p) D n u)
    (bd : c+(n+1) ≤ N) (sf : IsSemiformula ℒₛₑₜ (n+1) c)
    (cost : charge (allow b c)+1 ≤ l) :
    Compatible b c n T u (A.L.extend (point A.t O 0) (point A.t T 0) p)
      (A.L.push j₀ (point A.t O 0) (point A.t T 0) p) := by
  obtain ⟨⟨Y,pair,safe⟩,_⟩ := bank.1.2.2.2.2.2.2 _ _ bd sf
  have fit : Fit b c (n+1) := bd.trans bank.1.2.1.ge
  have next : Fit b (c+1) n := by
    unfold Fit at fit ⊢
    rwa [add_assoc c,add_comm (1 : V)]
  have inc := (Prior.iff_pair pair).mp (bank.2 _ _ fit sf)
  have room := bank.1.2.2.2.2.1
  have ri := room.rank next.code (lt_add_one c)
  have six : (5+1 : V) ≤ 1+1+1+1+1+1 := by norm_num
  have sr := six.trans (room.six next sf (lt_add_one c))
  have rh : allow b (c+1) < A.h := lt_of_le_of_lt (le_self_add.trans le_self_add)
    ((room.high next.code).trans_eq bank.1.2.2.1)
  have low := ri.trans rh.le
  have sm := append_valid A old.1 L.small.1.1
  have lg := append_valid A old.1 L.large.1.1
  have col := L.start.target
  unfold Compatible
  rw [Named.Raw.gives_bit pair.1 col low sm,Named.Raw.gives_bit pair.2 col low sm,
    Named.Raw.gives_bit pair.1 col low lg,Named.Raw.gives_bit pair.2 col low lg]
  exact ⟨conflict A L old ri sr rh cost inc safe,
    conflict A L old ri sr rh cost inc.flip safe.flip⟩

theorem Compatible.agree
    (ok : Compatible b c n T u a d)
    (left : bitAt b 11 ⟪c,n+1,T,u,a⟫ ∨ bitAt b 12 ⟪c,n+1,T,u,a⟫)
    (right : bitAt b 11 ⟪c,n+1,T,u,d⟫ ∨ bitAt b 12 ⟪c,n+1,T,u,d⟫) :
    (bitAt b 11 ⟪c,n+1,T,u,a⟫ ↔ bitAt b 11 ⟪c,n+1,T,u,d⟫) ∧
    (bitAt b 12 ⟪c,n+1,T,u,a⟫ ↔ bitAt b 12 ⟪c,n+1,T,u,d⟫) :=
  ⟨⟨fun x => right.resolve_right (ok.1 x),fun y => left.resolve_right (fun z => ok.2 z y)⟩,
    ⟨fun x => right.resolve_left (ok.2 x),fun y => left.resolve_left (fun z => ok.1 z y)⟩⟩

end Window
end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
